import Rule30.GrowingDiagonal

/-!
Return to exactly the same compiler on a single row every seven ticks,
and decode any intermediate word from a finite window on one row.
This is a simulation of the particular transducer defined in GrowingWord.
-/
namespace Rule30.Diagonal.GrowingWord
open Carrier

/-- Align the right edge at zero. -/
def front (x : Row) (t : Nat) : Row := fun i => run x t (i+t)

theorem front_run (x : Row) (n i : Nat) (j : Int) :
    run (front x n) i j = run x (n+i) (j+n) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem front_data (x : Row) (n : Nat) :
    pairAt (front x n) 0 = pairAt x n := by
  funext i
  simp only [pairAt,ray,Nat.zero_add,front_run]
  congr 2 <;> omega

theorem front_blank {x : Row} (h : Blank x) (n : Nat) : Blank (front x n) := by
  intro i hi
  have a := h.leading n (i+n+n) (by omega)
  simpa only [ray,Int.add_sub_cancel,front] using a

/-- Read the two cells at a cut. Only sites 0 through -(2*i+1) of
the current row enter the packed computation. -/
def digitAt (y : Row) (i : Nat) := (sample y i (-1),sample y i 0)

theorem digitAt_eq (y : Row) (i : Nat) : digitAt y i = pairAt y 0 i := by
  simp [digitAt,pairAt,sample_eq]

def readWord (y : Row) (m : Nat) : List Digit :=
  List.ofFn fun i : Fin m => digitAt y i.val

theorem window (x y : Row) (m : Nat) (h : ∀ j : Nat, j < 2*m → x (-↑j) = y (-↑j)) :
    readWord x m = readWord y m := by
  have r (t j : Nat) (lt : 2*t+j < 2*m) : ray x t (-↑j) = ray y t (-↑j) := by
    induction t generalizing j with
    | zero => simpa [ray,run] using h j (by omega)
    | succ t ih =>
      rw [Carrier.advance,Carrier.advance,
        show -(j:Int)-2= -↑(j+2) by omega,show -(j:Int)-1= -↑(j+1) by omega,
        ih _ (by omega), ih _ (by omega), ih _ (by omega)]
  unfold readWord
  congr 1
  funext i
  rw [digitAt,digitAt,sample_eq,sample_eq,sample_eq,sample_eq]
  exact Prod.ext (r i 1 (by omega)) (r i 0 (by omega))

theorem read_exact (w : List Digit) (n : Nat) :
    readWord (front (seed w) n) ((pad w).length+4*n) = state (pad w) n := by
  apply List.ext_getElem
  · simp [readWord,growth]
  intro i hi h
  simp only [readWord,List.getElem_ofFn,digitAt_eq,front_data,physical]
  exact inside _ _ i h

/-- If two complete diagonals agree, reconstruct the row to their left.
The first two bits are known. Backwards substitution then determines
two more bits per digit. -/
private theorem unique_left {x y : Row}
    (e : pairAt x 0 = pairAt y 0) (k : Nat) : x (-↑k) = y (-↑k) := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    have right : Commands.pair x 0 = Commands.pair y 0 := by
      simpa [Commands.pair,pairAt,ray,run] using congrFun e 0
    have suffix : pairAt (ray x 1) 0 = pairAt (ray y 1) 0 := by
      funext j
      simpa only [pairAt,Nat.zero_add,← Carrier.add] using congrFun e (1+j)
    have a (u : Row) : Commands.pair u k =
        Commands.back (fun i => ray u 1 (-↑i)) (Commands.pair u 0) k := by
      simpa only [Nat.zero_add] using Commands.back_at u 0 (fun i => ray u 1 (-↑i))
          (by intro i;rw [Nat.zero_add]) k
    have b (j : Nat) (le : j ≤ k) :
        Commands.back (fun i => ray x 1 (-↑i)) (Commands.pair x 0) j =
        Commands.back (fun i => ray y 1 (-↑i)) (Commands.pair y 0) j := by
      induction j with
      | zero => exact right
      | succ j prev => rw [Commands.back,Commands.back,prev (by omega), ih _ (by omega) suffix]
    exact congrArg Prod.snd ((a x).trans ((b _ (by omega)).trans (a y).symm))

theorem unique {x y : Row} (hx : Blank x) (hy : Blank y)
    (e : pairAt x 0 = pairAt y 0) : x = y := by
  funext i
  by_cases pos : 0 < i
  · exact (hx _ pos).trans (hy _ pos).symm
  simpa only [show -(↑(-i).toNat : Int) = i by omega] using unique_left e (-i).toNat

def build (w : List Digit) := (source.encoding parse).row (bits w)

theorem build_blank (w : List Digit) : Blank (build w) := source.right _ _

theorem build_load {w : List Digit} (h : w.length%7 = 0) :
    pairAt (build w) 0 = append w stock := by
  funext i
  have e : pairAt (build w) 0 i = Commands.pair (ray (build w) i) 0 := by
    simp [pairAt,Commands.pair]
  rw [e,build,source.plays,decode,source_label]
  by_cases lt : i < w.length
  · rw [List.getElem?_eq_getElem lt,inside _ _ _ lt];rfl
  rw [List.getElem?_eq_none (by omega),Option.getD_none]
  rw [show i=w.length+(i-w.length) by omega,beyond]
  unfold stock
  rw [show (w.length+(i-w.length))%7=(i-w.length)%7 by omega]

theorem seven {w : List Digit} (h : w.length%7 = 0) (n : Nat) :
    front (build w) (7*n) = build (state w (7*n)) := by
  apply unique (front_blank (build_blank w) _) (build_blank _)
  rw [front_data,build_load (w:=state w (7*n)) (by rw [growth];omega)]
  have s := Sweep.orbit (build_blank w) 0 (7*n)
  rwa [Nat.zero_add,build_load h,forever] at s

/-- After 7n ticks the *entire physical row* is the canonical
encoding of the new word, with a known translation. -/
theorem recoded (w : List Digit) (n : Nat) :
    front (seed w) (7*n) = build (state (pad w) (7*n)) := by
  have e : seed w = build (pad w) := by
    apply unique (blank w) (build_blank _)
    rw [loaded,build_load (aligned w)]
  rw [e,seven (aligned w)]


/-- The finite-window observer can recover the original payload at
any tick. This decoder includes a delimiter for arbitrary trailing zeros. -/
theorem original (w : List Digit) (n : Nat) :
    unpad (recover (readWord (front (seed w) n) ((pad w).length+4*n)) n) = w := by
  rw [read_exact,readback,unpad_pad]

/-- Even if the lengths are not supplied, identical physical rows
would imply identical last failures of period seven on the next diagonal.
This recovers the length as well as the payload. -/
theorem faithful {w v : List Digit} (n : Nat)
    (h : run (seed w) n = run (seed v) n) : w = v := by
  have g : front (seed w) n = front (seed v) n := by funext i; rw [front,front,h]
  have z : pairAt (seed w) (n+1) = pairAt (seed v) (n+1) := by
    rw [(blank w).advance,(blank v).advance,← front_data (seed w) n,← front_data (seed v) n,g]
  have a := frontier w n
  have b := frontier v n
  rw [z] at a
  dsimp only at a b
  have e : (pad w).length = (pad v).length := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro big
      have m := b.2.2 ((pad w).length+4*n+1) (by omega)
      rw [a.1,a.2.1] at m
      contradiction
    · apply Nat.le_of_not_gt
      intro big
      have m := a.2.2 ((pad v).length+4*n+1) (by omega)
      rw [b.1,b.2.1] at m
      contradiction
  exact (original w n).symm.trans (by rw [g,e,original])

/-- A finite growing word suffices to describe every physical tick
of every nonnegative stationary site. There are no unsampled ticks. -/
def read (w : List Digit) (t j : Nat) : Bool :=
  if t < j then false else
    let n := (t+j+1)/2
    let p := (state (pad w) n)[t-n]?.getD zero
    if (t+j)%2 = 0 then p.2 else p.1

theorem stationary (w : List Digit) (t j : Nat) :
    run (seed w) t j = read w t j := by
  rw [read]
  split
  · have e := (blank w).leading t (j+t) (by omega)
    simpa [ray] using e
  rename_i ge
  let n := (t+j+1)/2
  have len := (capacity w).1
  have ht : t-n < (state (pad w) n).length := by rw [growth];unfold n;omega
  have e := congrFun (physical w n) (t-n)
  rw [inside _ _ _ ht,pairAt,ray,ray] at e
  dsimp only
  rw [List.getElem?_eq_getElem ht,Option.getD_some,← e]
  unfold n
  split <;> dsimp only <;> congr 1 <;> omega

def fires (w : List Digit) (s : Nat) (pattern : List Bool) :=
  ∃ t, ∀ j : Fin pattern.length, read w t (s+j.val) = pattern.get j

theorem detector (w : List Digit) (s : Nat) (pattern : List Bool) (nz : pattern ≠ []) :
    (Detector.mk s pattern nz).eventually (seed w) ↔ fires w s pattern := by
  simp only [Detector.eventually,Detector.fires,fires,← stationary w,Int.natCast_add]


/-- Every fixed digit has a finite period, yet there is no common
eventual period for the part in use. A disagreement can always be
witnessed after allocation, arbitrarily far from the initial data. -/
theorem unbounded (w : List Digit) (p N : Nat) (pos : 0 < p) :
    ∃ t ≥ N, ∃ i ≥ N, i < (state (pad w) t).length ∧
      pairAt (seed w) t i ≠ pairAt (seed w) (t+p) i := by
  let x := seed w
  let b := (pad w).length+4*(N+p)+1
  have s := frontier w (N+p)
  have a := (frontier w N).2.2 b (by unfold b;omega)
  have ne : ∃ i ≥ N, pairAt x (N+1) i ≠ pairAt x (N+p+1) i := by
    by_cases e : pairAt x (N+1) b = pairAt x (N+p+1) b
    · refine ⟨b+7,by unfold b;omega,?_⟩
      intro he
      have eq : one = three := s.1.symm.trans (e.symm.trans (a.trans (he.trans s.2.1)))
      contradiction
    · exact ⟨b,by unfold b;omega,e⟩
  obtain ⟨i,hi,diff⟩ := ne
  let z := 2^(2*(i+1))
  have tt : 2*(i+1) < z := Nat.lt_two_pow_self
  refine ⟨N+1+z,by omega,i,hi,by rw [growth];omega,?_⟩
  rw [show N+1+z+p=N+p+1+z by omega,
    Sweep.read_at (blank w) (N+1) (Nat.lt_succ_self i),
    Sweep.read_at (blank w) (N+p+1) (Nat.lt_succ_self i)]
  exact diff

/-- Read a whole result during disjoint time intervals, then see
that same word again as input on the next, longer scan. -/
theorem handoff (w : List Digit) (n i : Nat)
    (hi : i < (state (pad w) (n+1)).length) :
    let m := (pad w).length
    let a := Sweep.start m n + 1
    let b := Sweep.start m (n+1)
    a+i < b ∧ pairAt (seed w) a i = (state (pad w) (n+1))[i] ∧
      pairAt (seed w) b i = (state (pad w) (n+1))[i] := by
  have bound : i < Sweep.width (pad w).length (n+1) := by rwa [growth] at hi
  have later := Sweep.disjoint (pad w).length (show n < n+1 by omega)
  dsimp only [Sweep.start]
  rw [show n + Sweep.offset (pad w).length n + 1=n+1+Sweep.offset (pad w).length n by omega,
    ← Sweep.link (blank w) bound, Sweep.output (blank w) bound, physical,inside _ _ _ hi]
  exact ⟨by omega,rfl,rfl⟩

end Rule30.Diagonal.GrowingWord
