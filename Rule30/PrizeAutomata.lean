import Rule30.Center

/-!
A finite bound for the third Rule 30 prize problem in a restricted model.
The input is the canonical binary expansion of the index, most significant
bit first. A deterministic finite automaton with output (DFAO) reads it
once. We count states, including the initial state. No restriction is
placed on the output on words with extra leading zeros.

Each positive prefix determines a list of output bits after reading
various common suffixes. On a finite sample, out-of-range bits are
unknown. Filling them with zeros or ones bounds the numeric value of
the list. Sorting disjoint intervals gives a linear-size certificate
of distinguishability. The initial state needs a separate check because
only the words 0 and 1w are canonical from that state.
-/
namespace Rule30.PrizeAutomata

structure Machine (n : Nat) where
  initial : Fin n
  step : Fin n → Bool → Fin n
  out : Fin n → Bool

variable {n N : Nat} {M : Machine n}

/-- State reached on the binary representation of t, with 0 encoded as 0. -/
def Machine.state (m : Machine n) (t : Nat) : Fin n :=
  if h : t < 2 then m.step m.initial (decide (t = 1))
  else m.step (m.state (t/2)) (decide (t%2 = 1))
termination_by t
decreasing_by omega

def Machine.Correct (m : Machine n) (limit : Nat) :=
  ∀ t < limit, m.out (m.state t) = run Counter.one t 0

private theorem append_bit (m : Machine n) {p : Nat} (pos : 0 < p) (b : Bool) :
    m.state (2*p + b.toNat) = m.step (m.state p) b := by
  rw [Machine.state, dif_neg (by omega), show (2*p + b.toNat)/2 = p by
    have := b.toNat_le
    omega]
  cases b <;> simp

private def extend (p : Nat) (w : List Bool) :=
  w.foldl (fun t b => 2*t + b.toNat) p

private theorem append_word (m : Machine n) {p : Nat} (pos : 0 < p) (w : List Bool) :
    m.state (extend p w) = w.foldl m.step (m.state p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    change m.state (extend (2*p+b.toNat) w) = w.foldl m.step (m.step (m.state p) b)
    rw [ih (by omega), append_bit m pos]

/-- Pack the center samples in increasing order of significance. -/
def samples (N : Nat) := Plan.Packed.pack (fun t => Counter.read t t) N

theorem samples_eq {t : Nat} (h : t < N) : (samples N).testBit t = run Counter.one t 0 := by
  simp [samples, Plan.Packed.pack_bit, h, Counter.read_eq, Carrier.ray]

private def score (f : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | w::ws => (f w).toNat + 2 * score f ws

private theorem score_mono {f g : List Bool → Bool}
    (h : ∀ w, (f w).toNat ≤ (g w).toNat) (ws : List (List Bool)) :
    score f ws ≤ score g ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    rw [score, score]
    have := h w
    omega

private def Machine.value (m : Machine n) (ws : List (List Bool)) (q : Fin n) :=
  score (fun w => m.out (w.foldl m.step q)) ws

private def bound (N data : Nat) (ws : List (List Bool)) (p : Nat) (fill : Bool) :=
  score (fun w =>
    let t := extend p w
    if t < N then data.testBit t else fill) ws

private theorem interval (correct : M.Correct N) (ws : List (List Bool)) {p : Nat}
    (pos : 0 < p) :
    bound N (samples N) ws p false ≤ M.value ws (M.state p) ∧
    M.value ws (M.state p) ≤ bound N (samples N) ws p true := by
  constructor <;> apply score_mono <;> intro w <;> rw [← append_word M pos w] <;>
    dsimp only <;> split
  · rename_i h
    rw [correct _ h, samples_eq h]
    exact Nat.le_refl _
  · exact Nat.zero_le _
  · rename_i h
    rw [correct _ h, samples_eq h]
    exact Nat.le_refl _
  · exact Bool.toNat_le _

private def excludesStart (N data : Nat) (ws : List (List Bool)) (p : Nat) :=
  (decide (2*p < N) && (data.testBit (2*p) != data.testBit 0)) ||
  decide (bound N data ws (2*p+1) true < bound N data ws 1 false) ||
  decide (bound N data ws 1 true < bound N data ws (2*p+1) false)

private theorem different_start (correct : M.Correct N) (ws : List (List Bool)) {p : Nat}
    (pos : 0 < p) (h : excludesStart N (samples N) ws p = true) :
    M.initial ≠ M.state p := by
  intro eq
  have even : M.state (2*p) = M.state 0 := by
    simpa [← eq, show M.state 0 = M.step M.initial false by rw [Machine.state]; rfl]
      using append_bit M pos false
  have odd : M.state (2*p+1) = M.state 1 := by
    simpa [← eq, show M.state 1 = M.step M.initial true by rw [Machine.state]; rfl]
      using append_bit M pos true
  have a := interval correct ws (show 0 < 2*p+1 by omega)
  have b := interval correct ws (show 0 < 1 by decide)
  rw [odd] at a
  simp only [excludesStart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  rcases h with (⟨lt,ne⟩|lt)|lt
  · apply ne
    rw [samples_eq lt, samples_eq (by omega), ← correct _ lt, ← correct 0 (by omega), even]
  · omega
  · omega

/-- A list in increasing order of response intervals. The suffixes are
listed from least to most significant in the numeric comparison. -/
def check (N data : Nat) (ws : List (List Bool)) : Nat → List Nat → Bool
  | _, [] => true
  | lo, p::ps =>
    decide (0 < p) && decide (lo ≤ bound N data ws p false) &&
    excludesStart N data ws p && check N data ws (bound N data ws p true + 1) ps

private theorem ordered (correct : M.Correct N) {ws : List (List Bool)} {lo : Nat}
    {ps : List Nat} (h : check N (samples N) ws lo ps = true) :
    (∀ p ∈ ps, M.initial ≠ M.state p ∧ lo ≤ M.value ws (M.state p)) ∧
    ps.Pairwise (fun p q => M.value ws (M.state p) < M.value ws (M.state q)) := by
  induction ps generalizing lo with
  | nil => simp
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨pos,low⟩,start⟩,tail⟩ := h
    obtain ⟨all,pair⟩ := ih tail
    obtain ⟨a,b⟩ := interval correct ws pos
    constructor
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨different_start correct ws pos start, by omega⟩
      · obtain ⟨ne,le⟩ := all q mem
        exact ⟨ne,by omega⟩
    · rw [List.pairwise_cons]
      refine ⟨fun q mem => ?_, pair⟩
      have := (all q mem).2
      omega

/-- Any successful certificate bounds every machine correct below N. -/
theorem state_bound (correct : M.Correct N) {ws : List (List Bool)} {ps : List Nat}
    (h : check N (samples N) ws 0 ps = true) : ps.length + 1 ≤ n := by
  obtain ⟨all,pair⟩ := ordered correct h
  let qs := M.initial :: ps.map M.state
  have unique : qs.Pairwise (· ≠ ·) := by
    rw [show qs = M.initial :: ps.map M.state by rfl, List.pairwise_cons, List.pairwise_map]
    constructor
    · intro q mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact (all p hp).1
    · exact pair.imp (fun {p q} lt eq => Nat.ne_of_lt lt (congrArg (M.value ws) eq))
  apply Classical.byContradiction
  intro small
  have len : qs.length = ps.length+1 := by simp [qs]
  obtain ⟨i,j,ij,jn,eq⟩ := Cascade.duplicate n (fun i => (qs[i]?.getD M.initial).val)
    (fun _ => Fin.isLt _)
  have hi : i < qs.length := by omega
  have hj : j < qs.length := by omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at eq
  exact List.pairwise_iff_getElem.mp unique i j hi hj ij (Fin.ext eq)

private def suffixes : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (suffixes k).flatMap (fun w => [w ++ [true], w ++ [false]]) ++ [[]]

-- Reproduce this list with python3 prize_automata.py 12 --certificate.
private def witnesses : List Nat :=
  [150, 93, 442, 144, 250, 501, 187, 221, 360, 418, 298, 201, 365, 421, 329, 409,
   207, 290, 171, 222, 300, 489, 10, 117, 463, 391, 266, 186, 481, 38, 43, 202,
   358, 46, 399, 61, 322, 289, 374, 44, 301, 228, 490, 146, 309, 511, 288, 295,
   311, 78, 500, 509, 139, 415, 246, 49, 157, 52, 59, 106, 402, 429, 440, 423,
   345, 245, 123, 297, 220, 125, 348, 133, 361, 342, 326, 379, 145, 444, 390, 274,
   163, 393, 152, 493, 20, 384, 308, 452, 40, 471, 137, 76, 488, 414, 25, 279,
   420, 317, 188, 82, 234, 89, 95, 50, 510, 99, 315, 6, 487, 86, 70, 27,
   80, 166, 233, 445, 304, 229, 343, 473, 331, 115, 121, 7, 404, 45, 18, 239,
   375, 372, 214, 172, 341, 211, 57, 158, 122, 495, 443, 387, 427, 352, 105, 468,
   357, 382, 363, 198, 457, 217, 258, 340, 204, 330, 456, 292, 388, 235, 178, 263,
   190, 88, 296, 294, 366, 140, 12, 412, 411, 261, 376, 439, 54, 100, 69, 164,
   21, 494, 189, 68, 119, 454, 269, 373, 507, 213, 92, 112, 90, 332, 160, 167,
   17, 339, 225, 36, 11, 338, 120, 177, 159, 466, 77, 458, 474, 248, 278, 465,
   438, 502, 405, 397, 478, 230, 104, 168, 299, 87, 351, 435, 475, 480, 156, 381,
   492, 127, 31, 362, 118, 242, 482, 212, 293, 447, 14, 403, 98, 406, 71, 185,
   215, 2, 325, 109, 314, 416, 323, 126, 285, 446, 32, 318, 270, 257, 400, 72,
   180, 22, 114, 451, 485, 392, 396, 277, 149, 5, 316, 268, 161, 335, 260, 110,
   195, 477, 428, 154, 244, 210, 255, 455, 344, 431, 413, 320, 368, 3, 505, 496,
   94, 453, 327, 272, 506, 434, 35, 83, 147, 276, 369, 165, 148, 441, 170, 377,
   334, 247, 34, 350, 333, 305, 107, 79, 265, 450, 240, 321, 60, 354, 395, 467,
   401, 219, 491, 181, 169, 483, 237, 271, 422, 63, 223, 111, 449, 73, 39, 53,
   209, 336, 19, 179, 101, 355, 26, 267, 23, 75, 359, 459, 476, 425, 226, 41,
   408, 192, 9, 174, 564, 287, 256, 206, 227, 191, 380, 176, 356, 129, 102, 194,
   183, 460, 383, 56, 461, 84, 241, 1, 469, 508, 462, 470, 324, 302, 203, 208,
   312, 124, 251, 499, 385, 283, 419, 16, 337, 319, 364, 85, 30, 464, 196, 47,
   448, 130, 134, 417, 253, 175, 437, 103, 231, 254, 13, 486, 62, 28, 367, 286,
   273, 162, 8, 182, 280, 262, 29, 58, 199, 155, 259, 407, 243, 81, 398, 116,
   424, 349, 131, 232, 15, 310, 389, 303, 24, 66, 353, 236, 205, 193, 484, 432,
   108, 370, 142, 307, 200, 135, 184, 138, 346, 410, 74, 55, 386, 394, 313, 433,
   136, 378, 503, 347, 275, 497, 479, 328, 238, 128, 97, 113, 282, 306, 96, 51,
   42, 151, 426, 498, 430, 719, 224, 4, 143, 91, 65, 284, 67, 33, 216, 197,
   291, 252, 132, 37, 64, 141, 249, 504, 436, 153, 472, 218, 371, 173, 264, 48]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem verified : check 4096 (samples 4096) (suffixes 3) 0 witnesses = true := by
  decide +kernel

/-- Exact prediction on the first 4096 center bits requires at least
513 states in a single binary DFAO. This is a finite state bound,
with no general time bound for an algorithm given the index. -/
theorem center_states (correct : M.Correct 4096) : 513 ≤ n := by
  have h := state_bound correct verified
  rw [show witnesses.length = 512 by decide +kernel] at h
  exact h

-- Replay a matching machine by traversing the tree of all positive
-- binary inputs once, separately checking the input consisting of 0.
private theorem has_path {k t : Nat} (pos : 0 < t) (lt : t < 2^k) :
    ∃ w : List Bool, w.length < k ∧ extend 1 w = t := by
  induction k generalizing t with
  | zero => simp at lt; omega
  | succ k ih =>
    by_cases one : t = 1
    · exact ⟨[], by simp, one.symm⟩
    rw [Nat.pow_succ] at lt
    obtain ⟨w,hw,eq⟩ := ih (t := t/2) (by omega) (by omega)
    refine ⟨w ++ [decide (t%2 = 1)], by simp [hw], ?_⟩
    unfold extend at *
    rw [List.foldl_append, eq, List.foldl_cons, List.foldl_nil]
    by_cases odd : t%2 = 1
    · rw [decide_eq_true odd, Bool.toNat_true]
      omega
    · rw [decide_eq_false odd, Bool.toNat_false]
      omega

private def Machine.replay (m : Machine n) (data : Nat) : Nat → Nat → Fin n → Bool
  | 0, _, _ => true
  | k+1, p, q =>
    (m.out q == data.testBit p) &&
    m.replay data k (2*p) (m.step q false) &&
    m.replay data k (2*p+1) (m.step q true)

private theorem Machine.agrees {m : Machine n} {data k p : Nat} {q : Fin n} {w : List Bool}
    (ok : m.replay data k p q = true) (short : w.length < k) :
    m.out (w.foldl m.step q) = data.testBit (extend p w) := by
  induction w generalizing k p q with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Machine.replay, Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.1
  | cons b w ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Machine.replay, Bool.and_eq_true] at ok
      have h : w.length < k := by simpa using short
      cases b
      · exact ih ok.1.2 h
      · exact ih ok.2 h

private theorem Machine.replay_correct {k : Nat}
    (zero : M.out (M.step M.initial false) = (samples (2^k)).testBit 0)
    (positive : M.replay (samples (2^k)) k 1 (M.step M.initial true) = true) :
    M.Correct (2^k) := by
  intro t lt
  rw [← samples_eq lt]
  by_cases hz : t = 0
  · subst t
    rw [show M.state 0 = M.step M.initial false by rw [Machine.state]; rfl]
    exact zero
  obtain ⟨w,hw,rfl⟩ := has_path (by omega : 0 < t) lt
  rw [append_word M (by decide), show M.state 1 = M.step M.initial true by rw [Machine.state]; rfl]
  exact Machine.agrees positive hw

-- The table is stored in 320-bit chunks, least significant first.
-- Both tables are reproducible with python3 prize_automata.py 12 --certificate.
private def joinChunks : List Nat → Nat
  | [] => 0
  | x::xs => x ||| (joinChunks xs <<< 320)

private def table : Nat := joinChunks
  [0x0801f0781d0701b06819060170581505013048110400f0380d0300b0280902007018050100300801,
   0x1003f0f83d0f03b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a8290a027098250902308821,
   0x1805f1785d1705b16859160571585515053148511404f1384d1304b1284912047118451104310841,
   0x2007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a067198651906318861,
   0x2809f2789d2709b26899260972589525093248912408f2388d2308b2288922087218852108320881,
   0x300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a1,
   0x380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1,
   0x400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1,
   0x47d1e4751c46d1a4651825d174591545113449114410f4390d4310b4290942107419054110340901,
   0x4fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d2248520,
   0x57d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d4250540,
   0x5fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d6258560,
   0x67d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d8260580,
   0x6fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a0,
   0x77dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c0,
   0x010cb7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e0,
   0x02897040d338caa1f0030282d1283302c050244c20d12034cd1346615c2e0043338c4107c933702d,
   0x060cb26c140f8383dc000a5a80b88d0801e0a1fe38cae010cb6a022040ba0b4352606d0f87c079cc,
   0x32c5b0847d2a8831981e14414390310701207cc800833078001185b0ac507301713cbe010402e811,
   0x38d380c497024222a8ba085241f40923524730490203e6a0f738db41308234c57000053dc9801c26,
   0x0c06d2b4c8130e331435350d400804204f70acad1709024c262ac0600cba1b4201400a0200339068,
   0x068833158614037490d40e0070dcaa10100084926d0d325c7c0dcf720409170212a8163bc4e7306d,
   0x38cd40189726ccd0442e1195702493028040840e328e30d4ba7fcc834c113503e06cc52f8910184c,
   0x1249b33405081240281513881058cb20cba06c922acb116cae1009b044cb04c247fcd323498159a8,
   0x2c44c3715738c5b014820584a19c5c0447d048b424c4f2ace3410316a0330340e0c4370183b2f83b,
   0x16c6d0583604456180180189009c8d3501d40093320900487a5500c20c50730121981f01c8216c7d,
   0x05d00050400687c124ca1580a13497390b40d828085541a01b0281e035381707c248577fc01350c8,
   0x08809060b42b81b091ff008010bcaa014220b40904c4334db400417008cd4e0ef7f820031cc4e031,
   0x0844a2443b02c31730561744c0a4ab080307fd864e05d09c080cc11551a82c4052043149025338f7,
   0x02897091cc7fc932f828244970087a0906520c02129b41ac40198e42081024c1f3509304c1f2b815,
   0x260920e01813c6d024407f813088ae32c562ac141444f1c02706c5b144000502d2c5a819c4c3280c,
   0x0080700c0519d0406cab38c0d3284c3148707c5125ce40a1ff1042124cbe38c4d0ccd344856180ad,
   0x00000000000000000000000000000000000000000000000000000000000000000000000000000200]

private def outputBits : Nat := joinChunks
  [0xf4d3b002379dedadfd4db8c6c683b4dfc0fcf313075c72ef880b6c71a41d4787ead4c3573ae4d19d,
   0x00000000000000000000000000000001c5e3c21e2c5a5e2bc08df5d28960d749a583e4279b40f864]

private def witness : Machine 513 where
  initial := ⟨512, by decide⟩
  step q b := ⟨((table >>> (10 * (2*q.val+b.toNat))) % 1024) % 513, Nat.mod_lt _ (by decide)⟩
  out q := outputBits.testBit q.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The state bound is sharp on these same canonical binary inputs. -/
theorem center_attained : ∃ m : Machine 513, m.Correct 4096 := by
  refine ⟨witness, Machine.replay_correct (k := 12) ?_ ?_⟩
  · rw [samples_eq (by decide)]
    decide +kernel
  · decide +kernel

/- A periodic tail reduces every sufficiently large binary prefix to
one of p representatives. Appending one bit doubles the prefix, so
discarding one period before the append discards two periods after it. -/
variable {T p : Nat}

private def reduce (T : Nat) (hp : 0 < p) (t : Nat) : Fin (T+p) :=
  ⟨if t < T then t else T + (t-T)%p, by
    have := Nat.mod_lt (t-T) hp
    split <;> omega⟩

private theorem reduce_shift (hp : 0 < p) {t : Nat} (later : T ≤ t) :
    reduce T hp (t+p) = reduce T hp t := by
  apply Fin.ext
  simp [reduce, show ¬ t < T by omega, show ¬ t+p < T by omega,
    show t+p-T = t-T+p by omega, Nat.add_mod_right]

private theorem reduce_preserves {α : Type} (hp : 0 < p) {f : Nat → α}
    (period : ∀ t ≥ T, f (t+p) = f t) (t : Nat) : f (reduce T hp t).val = f t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t < T+p
    · have eq : (reduce T hp t).val = t := by
        simp only [reduce, Nat.mod_eq_of_lt (show t-T < p by omega)]
        split <;> omega
      rw [eq]
    · have late : T ≤ t-p := by omega
      rw [show t = t-p+p by omega, reduce_shift hp late, period _ late]
      exact ih _ (by omega)

private theorem reduce_step (T : Nat) (hp : 0 < p) (t : Nat) (b : Bool) :
    reduce T hp (2*(reduce T hp t).val + b.toNat) = reduce T hp (2*t + b.toNat) := by
  apply reduce_preserves (f := fun i => reduce T hp (2*i + b.toNat)) hp
  intro i hi
  rw [show 2*(i+p)+b.toNat = 2*i+b.toNat+p+p by omega, reduce_shift hp (by omega),
      reduce_shift hp (by omega)]

/-- A single MSB-first machine works for all lengths if the center
eventually repeats. The transient and one copy of the period suffice. -/
theorem periodic_machine (hp : 0 < p) (rep : Center.Repeats Counter.one 0 T p) :
    ∃ m : Machine (T+p), ∀ N, m.Correct N := by
  let m : Machine (T+p) := {
    initial := ⟨0, by omega⟩
    step := fun q b => reduce T hp (2*q.val + b.toNat)
    out := fun q => run Counter.one q.val 0 }
  have state (t : Nat) : m.state t = reduce T hp t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rw [Machine.state]
      split
      · rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> rfl
      · rw [ih (t/2) (by omega)]
        change reduce T hp (2*(reduce T hp (t/2)).val + (decide (t%2 = 1)).toNat) = _
        rw [reduce_step]
        congr 1
        by_cases odd : t%2 = 1
        · rw [decide_eq_true odd, Bool.toNat_true]
          omega
        · rw [decide_eq_false odd, Bool.toNat_false]
          omega
  refine ⟨m, ?_⟩
  intro N t _
  rw [state]
  exact reduce_preserves (f := fun t => run Counter.one t 0) hp rep t

/-- Arbitrarily large response certificates would prove nonperiodicity.
The converse would require ruling out nonperiodic automatic sequences. -/
theorem certificates_aperiodic
    (unbounded : ∀ k : Nat, ∃ N ws, ∃ ps : List Nat, k ≤ ps.length ∧
      check N (samples N) ws 0 ps = true) :
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p := by
  rintro ⟨T,p,hp,rep⟩
  obtain ⟨m,correct⟩ := periodic_machine hp rep
  obtain ⟨N,ws,ps,le,h⟩ := unbounded (T+p)
  have := state_bound (correct N) h
  omega

private def finalMismatch (data : Nat) (k : Nat) :=
  (List.range 4).any fun a => data.testBit (4095-a) != data.testBit (4095-a-2^k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem mismatches :
    (List.range 12).all (finalMismatch (samples 4096)) = true := by
  decide +kernel

/-- For any proposed power-of-two period, a late pair of conflicting
samples bounds how early that tail can begin. -/
theorem center_power_two {k : Nat} (rep : Center.Repeats Counter.one 0 T (2^k)) :
    4093 ≤ T + 2^k := by
  by_cases h : k < 12
  · have step : 2^k ≤ 2048 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 11 by omega)
    have diff := List.all_eq_true.mp mismatches k (List.mem_range.mpr h)
    obtain ⟨a,ha,ne⟩ := List.any_eq_true.mp diff
    have ha := List.mem_range.mp ha
    have idx : 4095-a-2^k < 4096 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
    rw [bne_iff_ne, samples_eq (by omega : 4095-a < 4096), samples_eq idx] at ne
    apply Classical.byContradiction
    intro small
    apply ne
    have eq := rep (4095-a-2^k) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2^k ≤ 4095-a)] at eq
  · have large : 4096 ≤ 2^k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ k by omega)
    omega

end Rule30.PrizeAutomata
