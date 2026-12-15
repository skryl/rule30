import Rule30.DoubleLiveRoutePathsGate

/-!
Any ordinary finite program and any finite horizon, with one fixed
all-tick detector. The encoding length, position and sole possible
alarm time depend only on the label count and horizon. The physical
run verifies every possible path, so the size is exponential. No
observer times the checks or filters unselected detector hits.
-/
namespace Rule30.Two.Paths
open Ray (Label Table State)
open Feedback Feedback.Control
open Wall (detector)

variable {m h d : Nat} {p : Table m} {s : State m}

def pad (m h : Nat) := fallback (duration m h)
def extent (m h : Nat) := 42*duration m h+pad m h
def deadline (m h : Nat) := 13*extent m h+4

def base (p : Table m) (s : State m) (h d : Nat) :=
  Cross.seed (tape p s h) 2 d
def layout (p : Table m) (s : State m) (h d : Nat) :=
  Cross.board (base p s h d) (tape p s h) d

theorem ready (g : Cross.Clear (tape p s h) d) :
    Cross.Ready (base p s h d) (tape p s h) 2 d := by
  refine ⟨⟨fun _ hi => if_pos hi,?_⟩,g⟩
  intro i hi
  rw [base,Cross.seed,if_neg (by omega),if_pos (by omega),
    Int.zero_add,show (i:Int).toNat=i by omega]

theorem uniform (p : Table m) (s : State m) (h : Nat) :
    Cross.Clear (tape p s h) (pad m h) := by
  unfold pad fallback
  refine ⟨by omega,?_,Or.inl ⟨by omega,?_⟩⟩ <;> rw [timing] <;> omega

theorem pulse_with (g : Cross.Clear (tape p s h) d) (t : Nat) :
    detector.fires (run (layout p s h d) t) ↔
      t=13*(42*duration m h+d)+4 ∧
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [layout,(ready g).alarm (even p s h),Cross.distance,timing,correct]

theorem compact_pulse (p : Table m) (s : State m) (h t : Nat) :
    let d := Cross.delay (tape p s h)
    detector.fires (run (layout p s h d) t) ↔
      t=13*(42*duration m h+d)+4 ∧
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) :=
  pulse_with (Cross.clears _) t

def input (x y : Nat) := List.replicate x true ++ List.replicate y false
def parse (q : Label m) (v : List Bool) : State m := ⟨q,v.count true,v.count false⟩
def row (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :=
  layout p (parse q v) h (pad m h)

def encoding (p : Table m) (q : Label m) (h : Nat) :=
  patch Parity.period (fun _ => -66*↑(extent m h)) (fun _ => 72*extent m h+102) (row p q h)

theorem geometry (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :
    (encoding p q h).start v= -66*↑(extent m h) ∧
    ((encoding p q h).data v).length=72*extent m h+102 := by
  simp only [encoding,patch,List.length_ofFn,and_self]

theorem encoded (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :
    (encoding p q h).row v=row p q h v := by
  apply patched
  · intro i hi
    let n := extent m h
    let w := tape p (parse q v) h
    let j := (-66*(n:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have u : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact u ⟨_,Nat.mod_lt j Parity.period.positive⟩
    have a : Cross.distance w (pad m h)=n := by
      unfold w n extent Cross.distance
      rw [timing]
    have u : Pad.Fixed (Cross.strip w (pad m h)) n := by
      rw [← a];exact Cross.fixed _ _
    change i< -66*n at hi
    change Parity.period.read j=Cross.seed w 2 (pad m h) (i-6*↑(Cross.distance w (pad m h)))
    rw [a,e,Cross.seed,if_pos (by omega),u _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    unfold row layout Cross.board Wall.place base
    rw [Cross.distance,timing]
    change -66*↑(extent m h)+↑(72*extent m h+102:Nat)≤i at hi
    unfold extent at hi
    rw [Cross.seed,if_neg (by omega),if_neg (by omega)]

def installed (p : Table m) (s : State m) (h : Nat) :=
  (encoding p s.pc h).row (input s.x s.y)

theorem launch (p : Table m) (s : State m) (h : Nat) :
    installed p s h=layout p s h (pad m h) := by
  rw [installed,encoded,row,show parse s.pc (input s.x s.y)=s by
    simp [parse,input,List.count_replicate]]

theorem pulse (p : Table m) (s : State m) (h t : Nat) :
    detector.fires (run (installed p s h) t) ↔
      t=deadline m h ∧ ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [launch]
  exact pulse_with (uniform p s h) t

theorem bounded (p : Table m) (s : State m) (h : Nat) :
    detector.eventually (installed p s h) ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem family (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, detector.eventually (installed p s h) := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,(bounded _ _ _).mpr ⟨t,Nat.le_refl _,e⟩⟩
  rintro ⟨h,v⟩
  obtain ⟨t,_,e⟩ := (bounded _ _ _).mp v
  exact ⟨t,e⟩

end Rule30.Two.Paths
