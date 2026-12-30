(() => {
  const DIFFICULTIES = {
    easy:   { size: 6, label: 'Easy' },
    normal: { size: 8, label: 'Normal' },
    hard:   { size: 9, label: 'Hard' }
  };

  // Curated harmonious region palette (up to 9 distinct regions)
  const PALETTE = [
    '#c4b5fd', // Lavender
    '#fdba74', // Peach
    '#93c5fd', // Sky Blue
    '#86efac', // Mint
    '#fde047', // Butter Yellow
    '#f9a8d4', // Rose Pink
    '#67e8f9', // Aqua
    '#fca5a5', // Coral
    '#cbd5e1'  // Soft Slate
  ];

  const QUEEN_SVG = `
    <svg class="queen-icon" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">
      <path d="M5 16L3 5l5.5 5L12 4l3.5 6L21 5l-2 11H5zm14 3c0 .6-.4 1-1 1H6c-.6 0-1-.4-1-1v-1h14v1z"/>
    </svg>
  `;

  // Cell states: 0 = empty, 1 = manual X, 2 = queen
  let currentDiff = 'easy';
  let N = 6;
  let regions = [];     // N x N region IDs (0..N-1)
  let solution = [];    // array of length N: solution[row] = col
  let board = [];       // N x N cell states
  let history = [];     // undo stack
  let autoXEnabled = true;
  let isWon = false;

  // Timer
  let seconds = 0;
  let timerInterval = null;

  // Drag-to-mark state
  let isPointerDown = false;
  let hasDragged = false;
  let dragStart = null;
  let dragAction = null; // 'addX' | 'removeX'

  // DOM Elements
  const boardEl = document.getElementById('board');
  const timerEl = document.getElementById('timer');
  const bestTimeEl = document.getElementById('best-time');
  const queenCountEl = document.getElementById('queen-count');
  const statusMsgEl = document.getElementById('status-message');
  const diffBtns = document.querySelectorAll('.diff-btn');
  const toggleAutoX = document.getElementById('toggle-autox');
  const winModal = document.getElementById('win-modal');
  const winDiffEl = document.getElementById('win-diff');
  const winTimeEl = document.getElementById('win-time');

  /* ==================== PUZZLE GENERATOR ==================== */

  function shuffle(arr) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    return arr;
  }

  // Generate a valid queen placement: 1 per row, 1 per col, no adjacent (including diagonal)
  function generateQueenPlacement(size) {
    const cols = new Array(size).fill(-1);
    const usedCol = new Array(size).fill(false);

    function backtrack(row) {
      if (row === size) return true;
      const order = shuffle([...Array(size).keys()]);
      for (const col of order) {
        if (usedCol[col]) continue;
        if (row > 0 && Math.abs(cols[row - 1] - col) <= 1) continue;
        cols[row] = col;
        usedCol[col] = true;
        if (backtrack(row + 1)) return true;
        usedCol[col] = false;
      }
      return false;
    }

    backtrack(0);
    return cols;
  }

  // Grow N contiguous regions seeded from each queen's position
  function generateRegions(size, queens) {
    const grid = Array.from({ length: size }, () => new Array(size).fill(-1));
    const regionCells = Array.from({ length: size }, () => []);
    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]];

    for (let r = 0; r < size; r++) {
      const c = queens[r];
      grid[r][c] = r;
      regionCells[r].push([r, c]);
    }

    let filled = size;
    const total = size * size;

    while (filled < total) {
      // Collect regions that still have unassigned orthogonal neighbors
      const expandable = [];
      for (let id = 0; id < size; id++) {
        const neighbors = [];
        for (const [r, c] of regionCells[id]) {
          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < size && nc >= 0 && nc < size && grid[nr][nc] === -1) {
              neighbors.push([nr, nc]);
            }
          }
        }
        if (neighbors.length > 0) {
          expandable.push({ id, neighbors, weight: 1 / (regionCells[id].length + 0.5) });
        }
      }

      // Weighted pick favoring slightly smaller regions for balanced visuals
      const totalWeight = expandable.reduce((sum, item) => sum + item.weight, 0);
      let pick = Math.random() * totalWeight;
      let chosen = expandable[0];
      for (const item of expandable) {
        pick -= item.weight;
        if (pick <= 0) {
          chosen = item;
          break;
        }
      }

      const [nr, nc] = chosen.neighbors[Math.floor(Math.random() * chosen.neighbors.length)];
      grid[nr][nc] = chosen.id;
      regionCells[chosen.id].push([nr, nc]);
      filled++;
    }

    return grid;
  }

  // Fast solver to verify unique solution (stops at limit = 2)
  function countSolutions(regionGrid, size, limit = 2) {
    let count = 0;
    const usedCol = new Array(size).fill(false);
    const usedReg = new Array(size).fill(false);
    const placedCol = new Array(size).fill(-1);

    function solve(row) {
      if (row === size) {
        count++;
        return;
      }
      for (let col = 0; col < size; col++) {
        if (usedCol[col]) continue;
        if (row > 0 && Math.abs(placedCol[row - 1] - col) <= 1) continue;
        const reg = regionGrid[row][col];
        if (usedReg[reg]) continue;

        usedCol[col] = true;
        usedReg[reg] = true;
        placedCol[row] = col;

        solve(row + 1);
        if (count >= limit) return;

        usedCol[col] = false;
        usedReg[reg] = false;
      }
    }

    solve(0);
    return count;
  }

  function createUniquePuzzle(size) {
    let fallback = null;
    for (let attempt = 0; attempt < 150; attempt++) {
      const queens = generateQueenPlacement(size);
      const regionGrid = generateRegions(size, queens);
      if (!fallback) fallback = { queens, regionGrid };
      if (countSolutions(regionGrid, size, 2) === 1) {
        return { queens, regionGrid };
      }
    }
    return fallback;
  }

  /* ==================== GAME LOGIC ==================== */

  function startNewGame(diff = currentDiff) {
    currentDiff = diff;
    N = DIFFICULTIES[diff].size;
    isWon = false;
    history = [];
    winModal.classList.add('hidden');
    statusMsgEl.textContent = '';

    const puzzle = createUniquePuzzle(N);
    solution = puzzle.queens;
    regions = puzzle.regionGrid;
    board = Array.from({ length: N }, () => new Array(N).fill(0));

    boardEl.style.setProperty('--grid-size', N);
    updateBestTimeDisplay();
    resetTimer();
    buildBoardDOM();
    render();
  }

  function saveHistory() {
    history.push(board.map(row => [...row]));
    if (history.length > 100) history.shift();
  }

  function getPlacedQueens() {
    const queens = [];
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        if (board[r][c] === 2) queens.push([r, c]);
      }
    }
    return queens;
  }

  function getConflicts(queens) {
    const conflictSet = new Set();
    for (let i = 0; i < queens.length; i++) {
      for (let j = i + 1; j < queens.length; j++) {
        const [r1, c1] = queens[i];
        const [r2, c2] = queens[j];
        const sameRow = r1 === r2;
        const sameCol = c1 === c2;
        const sameRegion = regions[r1][c1] === regions[r2][c2];
        const touching = Math.abs(r1 - r2) <= 1 && Math.abs(c1 - c2) <= 1;

        if (sameRow || sameCol || sameRegion || touching) {
          conflictSet.add(`${r1},${c1}`);
          conflictSet.add(`${r2},${c2}`);
        }
      }
    }
    return conflictSet;
  }

  function isCellAutoBlocked(r, c, queens) {
    if (!autoXEnabled) return false;
    const reg = regions[r][c];
    for (const [qr, qc] of queens) {
      if (qr === r && qc === c) continue;
      if (
        qr === r ||
        qc === c ||
        regions[qr][qc] === reg ||
        (Math.abs(qr - r) <= 1 && Math.abs(qc - c) <= 1)
      ) {
        return true;
      }
    }
    return false;
  }

  function checkVictory(queens, conflicts) {
    if (queens.length === N && conflicts.size === 0) {
      isWon = true;
      stopTimer();
      saveBestTime(currentDiff, seconds);
      updateBestTimeDisplay();

      winDiffEl.textContent = `${DIFFICULTIES[currentDiff].label} (${N}×${N})`;
      winTimeEl.textContent = formatTime(seconds);
      setTimeout(() => {
        winModal.classList.remove('hidden');
        launchConfetti();
      }, 280);
    }
  }

  /* ==================== RENDERING & INPUT ==================== */

  function buildBoardDOM() {
    boardEl.innerHTML = '';
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const cell = document.createElement('div');
        cell.className = 'cell';
        cell.dataset.r = r;
        cell.dataset.c = c;
        cell.style.backgroundColor = PALETTE[regions[r][c] % PALETTE.length];

        // Smart region borders
        if (r > 0 && regions[r - 1][c] !== regions[r][c]) cell.classList.add('b-top');
        if (c < N - 1 && regions[r][c + 1] !== regions[r][c]) cell.classList.add('b-right');
        if (r < N - 1 && regions[r + 1][c] !== regions[r][c]) cell.classList.add('b-bottom');
        if (c > 0 && regions[r][c - 1] !== regions[r][c]) cell.classList.add('b-left');

        cell.addEventListener('pointerdown', (e) => handlePointerDown(e, r, c));
        cell.addEventListener('pointerenter', () => handlePointerEnter(r, c));
        cell.addEventListener('contextmenu', (e) => {
          e.preventDefault();
          handleRightClick(r, c);
        });

        boardEl.appendChild(cell);
      }
    }
  }

  function render() {
    const queens = getPlacedQueens();
    const conflicts = getConflicts(queens);

    const cells = boardEl.children;
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const cell = cells[r * N + c];
        const state = board[r][c];
        const key = `${r},${c}`;

        cell.classList.toggle('conflict', conflicts.has(key));

        if (state === 2) {
          cell.innerHTML = QUEEN_SVG;
        } else if (state === 1) {
          cell.innerHTML = '<span class="mark-x">×</span>';
        } else if (isCellAutoBlocked(r, c, queens)) {
          cell.innerHTML = '<span class="mark-autox">×</span>';
        } else {
          cell.innerHTML = '';
        }
      }
    }

    queenCountEl.textContent = `Queens: ${queens.length} / ${N}`;
    if (conflicts.size > 0) {
      statusMsgEl.className = 'status-message';
      statusMsgEl.textContent = 'Conflict detected!';
    } else if (!statusMsgEl.classList.contains('info')) {
      statusMsgEl.textContent = '';
    }

    if (!isWon) checkVictory(queens, conflicts);
  }

  function handlePointerDown(e, r, c) {
    if (isWon || e.button !== 0) return;
    isPointerDown = true;
    hasDragged = false;
    dragStart = { r, c };
    dragAction = null;
  }

  function handlePointerEnter(r, c) {
    if (!isPointerDown || isWon) return;
    if (!hasDragged) {
      if (r === dragStart.r && c === dragStart.c) return;
      const startState = board[dragStart.r][dragStart.c];
      if (startState === 2) return; // Don't initiate X-drag from a queen

      hasDragged = true;
      saveHistory();
      dragAction = startState === 1 ? 'removeX' : 'addX';
      applyDragToCell(dragStart.r, dragStart.c);
    }
    applyDragToCell(r, c);
    render();
  }

  function applyDragToCell(r, c) {
    if (board[r][c] === 2) return; // Never overwrite queens while dragging
    if (dragAction === 'addX' && board[r][c] === 0) {
      board[r][c] = 1;
    } else if (dragAction === 'removeX' && board[r][c] === 1) {
      board[r][c] = 0;
    }
  }

  window.addEventListener('pointerup', () => {
    if (!isPointerDown) return;
    if (!hasDragged && dragStart && !isWon) {
      handleClick(dragStart.r, dragStart.c);
    }
    isPointerDown = false;
    hasDragged = false;
    dragStart = null;
    dragAction = null;
  });

  function handleClick(r, c) {
    saveHistory();
    statusMsgEl.classList.remove('info');
    const queens = getPlacedQueens();
    const state = board[r][c];

    if (state === 0) {
      // If visually blocked by Auto-X, jump straight to Queen on click
      board[r][c] = isCellAutoBlocked(r, c, queens) ? 2 : 1;
    } else if (state === 1) {
      board[r][c] = 2;
    } else {
      board[r][c] = 0;
    }
    render();
  }

  function handleRightClick(r, c) {
    if (isWon) return;
    saveHistory();
    statusMsgEl.classList.remove('info');
    board[r][c] = board[r][c] === 2 ? 0 : 2;
    render();
  }

  /* ==================== CONTROLS ==================== */

  document.getElementById('btn-undo').addEventListener('click', () => {
    if (history.length === 0 || isWon) return;
    board = history.pop();
    render();
  });

  document.getElementById('btn-clear').addEventListener('click', () => {
    if (isWon) return;
    saveHistory();
    board = Array.from({ length: N }, () => new Array(N).fill(0));
    render();
  });

  document.getElementById('btn-new').addEventListener('click', () => startNewGame(currentDiff));
  document.getElementById('btn-play-again').addEventListener('click', () => startNewGame(currentDiff));

  document.getElementById('btn-hint').addEventListener('click', () => {
    if (isWon) return;

    // 1. Check if the player placed an incorrect queen
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        if (board[r][c] === 2 && solution[r] !== c) {
          flashCell(r, c);
          statusMsgEl.className = 'status-message info';
          statusMsgEl.textContent = 'Hint: That queen is in the wrong spot.';
          return;
        }
      }
    }

    // 2. Otherwise reveal one unplaced correct queen
    const missingRows = [];
    for (let r = 0; r < N; r++) {
      if (board[r][solution[r]] !== 2) missingRows.push(r);
    }

    if (missingRows.length > 0) {
      saveHistory();
      const row = missingRows[Math.floor(Math.random() * missingRows.length)];
      const col = solution[row];
      board[row][col] = 2;
      render();
      flashCell(row, col);
      statusMsgEl.className = 'status-message info';
      statusMsgEl.textContent = 'Hint: Placed a queen for you!';
    }
  });

  function flashCell(r, c) {
    const cell = boardEl.children[r * N + c];
    if (!cell) return;
    cell.classList.remove('hint-flash');
    void cell.offsetWidth;
    cell.classList.add('hint-flash');
    setTimeout(() => cell.classList.remove('hint-flash'), 1600);
  }

  diffBtns.forEach(btn => {
    btn.addEventListener('click', () => {
      diffBtns.forEach(b => {
        b.classList.remove('active');
        b.setAttribute('aria-selected', 'false');
      });
      btn.classList.add('active');
      btn.setAttribute('aria-selected', 'true');
      startNewGame(btn.dataset.diff);
    });
  });

  toggleAutoX.addEventListener('change', (e) => {
    autoXEnabled = e.target.checked;
    render();
  });

  /* ==================== TIMER & BEST TIME ==================== */

  function formatTime(sec) {
    const m = String(Math.floor(sec / 60)).padStart(2, '0');
    const s = String(sec % 60).padStart(2, '0');
    return `${m}:${s}`;
  }

  function resetTimer() {
    stopTimer();
    seconds = 0;
    timerEl.textContent = '00:00';
    timerInterval = setInterval(() => {
      seconds++;
      timerEl.textContent = formatTime(seconds);
    }, 1000);
  }

  function stopTimer() {
    if (timerInterval) {
      clearInterval(timerInterval);
      timerInterval = null;
    }
  }

  function saveBestTime(diff, sec) {
    const key = `queens_best_${diff}`;
    const prev = localStorage.getItem(key);
    if (!prev || sec < Number(prev)) {
      localStorage.setItem(key, String(sec));
    }
  }

  function updateBestTimeDisplay() {
    const best = localStorage.getItem(`queens_best_${currentDiff}`);
    bestTimeEl.textContent = best ? formatTime(Number(best)) : '--:--';
  }

  /* ==================== CONFETTI ==================== */

  function launchConfetti() {
    const canvas = document.getElementById('confetti-canvas');
    const ctx = canvas.getContext('2d');
    canvas.width = window.innerWidth;
    canvas.height = window.innerHeight;

    const pieces = Array.from({ length: 90 }, () => ({
      x: Math.random() * canvas.width,
      y: -20 - Math.random() * 140,
      w: 6 + Math.random() * 6,
      h: 10 + Math.random() * 6,
      color: PALETTE[Math.floor(Math.random() * PALETTE.length)],
      vx: (Math.random() - 0.5) * 4,
      vy: 3 + Math.random() * 4,
      rot: Math.random() * Math.PI * 2,
      vrot: (Math.random() - 0.5) * 0.2
    }));

    let frames = 0;
    function tick() {
      ctx.clearRect(0, 0, canvas.width, canvas.height);
      pieces.forEach(p => {
        p.x += p.vx;
        p.y += p.vy;
        p.rot += p.vrot;
        ctx.save();
        ctx.translate(p.x, p.y);
        ctx.rotate(p.rot);
        ctx.fillStyle = p.color;
        ctx.fillRect(-p.w / 2, -p.h / 2, p.w, p.h);
        ctx.restore();
      });
      if (++frames < 150) {
        requestAnimationFrame(tick);
      } else {
        ctx.clearRect(0, 0, canvas.width, canvas.height);
      }
    }
    tick();
  }

  // Initialize
  startNewGame('easy');
})();
