import Rule30.DoubleRelayBobbinTrackHeddleSettlePort
import Rule30.DoubleRelayBobbinTrackHeddleHold

/-! The all-high register still admits digits on its first open
column. At an opening a freshly generated bit at site five determines
whether the same column produces the clock-free contact word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
set_option Elab.async false

def signal (x : Row) (t : Nat) :=
  (∀ i : Nat,i<8 → run x (t+i) 3=false) ∧ run x (t+8) 3=true

def quiet (x : Row) := x 5=false ∧ x 6=false

def contact (x : Row) (n : Nat) := quiet (run x (11*n))

variable {x : Row}

/-- At offset one the input of the gate is the actual NOR of the
two open data sites. -/
theorem port (h : Hold.Safe x true) :
    run x 1 5=true ↔ quiet x := by
  change (x 4 ^^ (x 5 || x 6))=true ↔ _
  rw [h.result.2.2,quiet]
  cases x 5 <;> cases x 6 <;> decide

theorem channel (h : Hold.Safe x true) (u : Bool) :
    let y := Settle.put (run x 1) 5 u
    run y 1 4=u ∧ run y 2 3= !u := by
  have r := h.result
  have q : x 1=true := h.1.2.2.2
  have z : x 0=false := h.1.2.2.1
  let y := Settle.put (run x 1) 5 u
  have a : y 1=true := by
    change (x 0 ^^ (x 1 || x 2))=true
    rw [z,q];rfl
  have b : y 2=false := by
    change (x 1 ^^ (x 2 || x 3))=false
    rw [q,r.1];rfl
  have c : y 3=false := by
    change (x 2 ^^ (x 3 || x 4))=false
    rw [r.1,r.2.1];rfl
  have d : y 4=false := by
    change (x 3 ^^ (x 4 || x 5))=false
    rw [r.2.1,r.2.2];rfl
  have e : y 5=u := rfl
  change (y 3 ^^ (y 4 || y 5))=u ∧
    ((y 1 ^^ (y 2 || y 3)) ^^ ((y 2 ^^ (y 3 || y 4)) || (y 3 ^^ (y 4 || y 5))))= !u
  rw [a,b,c,d,e]
  cases u <;> decide

theorem transfers (h : Hold.Safe x true) : run x 3 3= !run x 1 5 := by
  have g := (channel h (run x 1 5)).2
  have e : Settle.put (run x 1) 5 (run x 1 5)=run x 1 := by
    funext i
    simp [Settle.put]
    intro a;rw [a]
  rw [e,←run_add] at g
  exact g

/-- Site four stays high during the entire quiet gap. -/
private theorem barrier (h : Hold.Safe x true) (g : quiet x) (i : Nat)
    (l : i<9) : run x (2+i) 3=false ∧ run x (2+i) 4=true := by
  induction i with
  | zero =>
    have e := (port h).mpr g
    have a : run x 1 2=false := by
      change (x 1 ^^ (x 2 || x 3))=false
      rw [h.1.2.2.2,h.result.1];rfl
    have b : run x 1 3=false := by
      change (x 2 ^^ (x 3 || x 4))=false
      rw [h.result.1,h.result.2.1];rfl
    have c : run x 1 4=false := by
      change (x 3 ^^ (x 4 || x 5))=false
      rw [h.result.2.1,h.result.2.2];rfl
    change (run x 1 2 ^^ (run x 1 3 || run x 1 4))=false ∧
      (run x 1 3 ^^ (run x 1 4 || run x 1 5))=true
    rw [a,b,c,e]
    decide
  | succ i ih =>
    have v : run x (2+i) 2=true := by
      have e := h.trace (2+i)
      have f : ∀ j : Fin 8, Hold.out true (2+j.val)=true := by decide
      exact e.trans (f ⟨i,by omega⟩)
    have e := ih (by omega)
    change (run x (2+i) 2 ^^ (run x (2+i) 3 || run x (2+i) 4))=false ∧
      (run x (2+i) 3 ^^ (run x (2+i) 4 || run x (2+i) 5))=true
    rw [v,e.1,e.2];exact ⟨rfl,rfl⟩

theorem slot (h : Hold.Safe x true) : signal x 3 ↔ quiet x := by
  constructor
  · intro a
    have g := a.1 0 (by decide)
    rw [Nat.add_zero,transfers h] at g
    exact (port h).mp (by simpa using g)
  intro a
  refine ⟨?_,(h.cycle 1).result.2.1⟩
  intro i l
  rw [show 3+i=2+(i+1) by omega]
  exact (barrier h a (i+1) (by omega)).1

/-- Sliding a single column distinguishes contacts without phase,
including the cases between two adjacent eleven-tick turns. -/
theorem report (h : Hold.Safe x true) (t : Nat) :
    signal x t ↔ t%11=3 ∧ contact x (t/11) := by
  let n := t/11
  have a : 11*n≤t := by unfold n;omega
  have c : t<11*(n+1) := by unfold n;omega
  have b := h.cycle n
  constructor
  · intro v
    have e : 11*n<t := by
      by_cases k : 11*n=t
      · have p := v.1 0 (by decide)
        rw [Nat.add_zero,←k,b.result.2.1] at p;contradiction
      omega
    have q : t≤11*n+3 := by
      apply Nat.le_of_not_lt
      intro z
      have p := v.1 (11*(n+1)-t) (by omega)
      rw [Nat.add_sub_of_le (by omega),(h.cycle (n+1)).result.2.1] at p
      contradiction
    have d : contact x n := by
      have p := v.1 (11*n+3-t) (by omega)
      rw [Nat.add_sub_of_le q,run_add,transfers b] at p
      exact (port b).mp (by simpa using p)
    have k : t=11*n+3 := by
      by_cases z : t<11*n+3
      · have p := ((slot b).mpr d).1 (t+8-(11*n+3)) (by omega)
        rw [←run_add,show 11*n+(3+(t+8-(11*n+3)))=t+8 by omega,v.2] at p
        contradiction
      omega
    exact ⟨by omega,d⟩
  rintro ⟨p,q⟩
  have k : t=11*n+3 := by unfold n;omega
  have e := (slot b).mpr q
  rw [k,signal]
  simp only [signal] at e
  simpa only [←run_add,Nat.add_assoc] using e

private def anchor := install fun i => decide (i≤4)

private theorem expect : Hold.Safe anchor true := Hold.high (armed _) rfl rfl rfl

/-- If the new input is high, the contact reaches site three.
The eastern cells, including the ordinary garbage from the replaced
input, cannot affect its eight lows and terminating high. -/
private theorem same (h : Hold.Safe x true) :
    let y := Settle.put (run x 1) 5 true
    ∀t : Nat, t≤9 → ∀i : Int, i≤4 → run y (1+t) i=run anchor (2+t) i := by
  let y := Settle.put (run x 1) 5 true
  have e (i : Int) (l : i≤4) : x i=anchor i := by
    by_cases z : i<2
    · rw [h.1.west i z]
      simp [anchor,install,z]
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl
    · exact h.result.1
    · exact h.result.2.1
    exact h.result.2.2
  have g (i : Int) (l : i≤5) : y i=run anchor 1 i := by
    by_cases z : i≤3
    · rw [show y=Settle.put (run x 1) 5 true from rfl,Settle.put,if_neg (by omega)]
      change localRule (x (i-1)) (x i) (x (i+1))= _
      rw [e _ (by omega),e _ (by omega),e _ (by omega)]
      rfl
    rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
    · change (x 3 ^^ (x 4 || x 5))=false
      rw [h.result.2.1,h.result.2.2];rfl
    rfl
  dsimp only
  intro t l i q
  change run y (1+t) i=_
  induction t generalizing i with
  | zero =>
    change localRule (y (i-1)) (y i) (y (i+1))=
      localRule (run anchor 1 (i-1)) (run anchor 1 i) (run anchor 1 (i+1))
    rw [g _ (by omega),g _ (by omega),g _ (by omega)]
  | succ t ih =>
    change localRule (run y (1+t) (i-1)) (run y (1+t) i) (run y (1+t) (i+1))=
      localRule (run anchor (2+t) (i-1)) (run anchor (2+t) i) (run anchor (2+t) (i+1))
    rw [ih (by omega) _ (by omega),ih (by omega) _ q]
    by_cases d : i+1≤4
    · rw [ih (by omega) _ d]
    have v : i=4 := by omega
    rw [v,localRule,localRule,(barrier expect ⟨rfl,rfl⟩ t (by omega)).2,
        Bool.true_or,Bool.true_or]

theorem use (h : Hold.Safe x true) (u : Bool) :
    signal (Settle.put (run x 1) 5 u) 2 ↔ u=true := by
  constructor
  · intro g
    have p := g.1 0 (by decide)
    rw [Nat.add_zero,(channel h u).2] at p
    simpa using p
  rintro rfl
  have eq := same h
  constructor
  · intro i l
    rw [show 2+i=1+(1+i) by omega,eq _ (by omega) _ (by decide)]
    exact (barrier expect ⟨rfl,rfl⟩ _ (by omega)).1
  rw [show 2+8=1+9 by decide,eq _ (by decide) _ (by decide)]
  exact (expect.cycle 1).result.2.1

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
