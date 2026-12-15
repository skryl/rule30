import Rule30.TwoReachPoolGate

/-!
For each fixed label count a quadratic-in-horizon bound on the
physical width and alarm date. The same stationary detector sees
either one hit at that date or no hits at all. The horizon still
enters the finite installation.
-/
namespace Rule30.Two.Reach.Pool
open Ray (Label Table State)
open Feedback Feedback.Control
open Wall (detector)

variable {m h d : Nat} {p : Table m} {s : State m} {b : Bool}

def pad (b : Bool) (q : Label m) (h : Nat) := fallback (duration b q h)
def extent (b : Bool) (q : Label m) (h : Nat) := 42*duration b q h+pad b q h
def deadline (b : Bool) (q : Label m) (h : Nat) := 13*extent b q h+4

def base (b : Bool) (p : Table m) (s : State m) (h d : Nat) :=
  Cross.seed (tape b p s h) 2 d
def layout (b : Bool) (p : Table m) (s : State m) (h d : Nat) :=
  Cross.board (base b p s h d) (tape b p s h) d

theorem ready (g : Cross.Clear (tape b p s h) d) :
    Cross.Ready (base b p s h d) (tape b p s h) 2 d := by
  refine ⟨⟨fun _ hi => if_pos hi,?_⟩,g⟩
  intro i hi
  rw [base,Cross.seed,if_neg (by omega),if_pos (by omega),
    Int.zero_add,show (i:Int).toNat=i by omega]

theorem uniform (b : Bool) (p : Table m) (s : State m) (h : Nat) :
    Cross.Clear (tape b p s h) (pad b s.pc h) := by
  unfold pad fallback
  refine ⟨by omega,?_,Or.inl ⟨by omega,?_⟩⟩ <;> rw [timing] <;> omega

theorem pulse_with (g : Cross.Clear (tape b p s h) d) (t : Nat) :
    detector.fires (run (layout b p s h d) t) ↔
      t=13*(42*duration b s.pc h+d)+4 ∧
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [layout,(ready g).alarm (even b p s h),Cross.distance,timing,correct]

theorem compact_pulse (b : Bool) (p : Table m) (s : State m) (h t : Nat) :
    let d := Cross.delay (tape b p s h)
    detector.fires (run (layout b p s h d) t) ↔
      t=13*(42*duration b s.pc h+d)+4 ∧
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) :=
  pulse_with (Cross.clears _) t

def row (b : Bool) (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :=
  layout b p (Paths.parse q v) h (pad b q h)

def encoding (b : Bool) (p : Table m) (q : Label m) (h : Nat) :=
  patch Parity.period (fun _ => -66*↑(extent b q h)) (fun _ => 72*extent b q h+102) (row b p q h)

theorem geometry (b : Bool) (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :
    (encoding b p q h).start v= -66*↑(extent b q h) ∧
    ((encoding b p q h).data v).length=72*extent b q h+102 := by
  simp only [encoding,patch,List.length_ofFn,and_self]

theorem resources (q : Label m) (h : Nat) :
    let u := (8*(m+1)+23)*(choices m)^(m+1)*((h+1)*(h+2)/2)+4
    extent true q h≤85762*u+15 ∧ deadline true q h≤13*(85762*u+15)+4 := by
  have g := quadratic q h
  unfold deadline extent pad fallback
  omega

theorem encoded (b : Bool) (p : Table m) (q : Label m) (h : Nat) (v : List Bool) :
    (encoding b p q h).row v=row b p q h v := by
  apply patched
  · intro i hi
    let n := extent b q h
    let w := tape b p (Paths.parse q v) h
    let j := (-66*(n:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have u : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact u ⟨_,Nat.mod_lt j Parity.period.positive⟩
    have a : Cross.distance w (pad b q h)=n := by
      unfold w n extent Cross.distance
      rw [timing];rfl
    have u : Pad.Fixed (Cross.strip w (pad b q h)) n := by
      rw [← a];exact Cross.fixed _ _
    change i< -66*n at hi
    change Parity.period.read j=Cross.seed w 2 (pad b q h) (i-6*↑(Cross.distance w (pad b q h)))
    rw [a,e,Cross.seed,if_pos (by omega),u _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    unfold row layout Cross.board Wall.place base
    rw [Cross.distance,timing]
    change -66*↑(extent b q h)+↑(72*extent b q h+102:Nat)≤i at hi
    unfold extent at hi
    simp only [Paths.parse,Cross.seed]
    rw [if_neg (by omega),if_neg (by omega)]

def installed (b : Bool) (p : Table m) (s : State m) (h : Nat) :=
  (encoding b p s.pc h).row (Paths.input s.x s.y)

theorem launch (b : Bool) (p : Table m) (s : State m) (h : Nat) :
    installed b p s h=layout b p s h (pad b s.pc h) := by
  rw [installed,encoded,row,show Paths.parse s.pc (Paths.input s.x s.y)=s by
    simp [Paths.parse,Paths.input,List.count_replicate]]

theorem pulse (b : Bool) (p : Table m) (s : State m) (h t : Nat) :
    detector.fires (run (installed b p s h) t) ↔
      t=deadline b s.pc h ∧ ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [launch]
  exact pulse_with (uniform b p s h) t

theorem bounded (b : Bool) (p : Table m) (s : State m) (h : Nat) :
    detector.eventually (installed b p s h) ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem family (b : Bool) (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, detector.eventually (installed b p s h) := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,(bounded _ _ _ _).mpr ⟨t,Nat.le_refl _,e⟩⟩
  rintro ⟨t,v⟩
  obtain ⟨n,_,e⟩ := (bounded _ _ _ _).mp v
  exact ⟨n,e⟩

end Rule30.Two.Reach.Pool
