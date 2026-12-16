import Rule30.CompassQueueFlareHeraldPulse

/-! Inspect two neighboring cells once, on the first physical pulse.
An equivalent test on the certified trials keeps the preceding 24
values of the data cell. Neither test is given a contact date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
open Rounds (cycle walk waits due)
open Fast (Top)
set_option Elab.async false

def beacon (x : Row) (a : Int) := x (a+17) && !x (a+18)
structure Result (x : Row) (n t : Nat) (b : Bool) : Prop where
  pulse : Port.firstPulse x (site n) t
  pair : beacon (run x t) (site n)=b
  enough : 24≤t
  before : (!run x (t-24) (site n+10))=b
  lands : first x (t+31+26*n)

variable {x : Row} {a : Int} {n t j y k : Nat} {b : Bool}

theorem Result.lift (r : Result (run x j) n t b)
    (h : ∀ i<j, ¬Port.pulse (run x i) (site n)) (f : ∀ i<j, ¬lit (run x i)) :
    Result x n (j+t) b := by
  constructor
  · refine ⟨by rw [run_add];exact r.pulse.1,?_⟩
    intro i hi
    by_cases p : i<j
    · exact h i p
    rw [show i=j+(i-j) by omega,run_add]
    exact r.pulse.2 _ (by omega)
  · rw [run_add];exact r.pair
  · have := r.enough;omega
  · have := r.enough
    rw [show j+t-24=j+(t-24) by omega,run_add]
    exact r.before
  rw [show j+t+31+26*n=j+(t+31+26*n) by omega]
  exact first.shift r.lands f

def witness (b : Bool) (z : Nat) :=
  let p := walk (cycle (cycle z)) 9
  ((!((walk z 7).testBit 10))==b) && ((p.testBit 17 && !p.testBit 18)==b) && waits due 3 z

private theorem extend (h : waits (witness b) k y=true) : waits due (k+3) y=true := by
  induction k generalizing y with
  | zero => simp only [waits,witness,Bool.and_eq_true] at h; simp only [waits,Bool.and_eq_true]; exact h.2
  | succ k ih =>
    rw [waits,Bool.and_eq_true] at h
    rw [show k+1+3=k+3+1 by omega,waits,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

private theorem finalVisit (v : Armed x a) (h : Top x a y) (e : waits due 3 y=true) :
    Top (run x 31) a (walk (cycle (cycle y)) 9) := by
  rw [waits,Bool.and_eq_true,beq_iff_eq,waits,Bool.and_eq_true,beq_iff_eq] at e
  have w := v.rearmed ((Rounds.reading v h).trans e.1)
  have g : Top (run x 11) a (cycle y) := Rounds.path v h (by decide)
  have u := w.rearmed ((Rounds.reading w g).trans e.2.1)
  rw [show 31=11+(11+9) by decide,run_add,run_add]
  exact Rounds.path u (Rounds.path w g (by decide)) (by decide)

theorem selected (v : Armed x (site n)) (h : Top x (site n) y) (c : y%512=120)
    (e : waits (witness b) k y=true) : Result x n (11*k+31) b := by
  have r : Port.Rest x (site n) := ⟨v.1,(Rounds.packed h _).trans c⟩
  have f := Rounds.alarm v h (extend e)
  rw [show 11*(k+3)+11+flightTime n=11*k+31+31+26*n by unfold flightTime;omega] at f
  obtain ⟨t,p,l⟩ := (r.delay _).mp f
  rw [show t=11*k+31 by omega] at p
  obtain ⟨z,q,u,w,_⟩ := Rounds.through v h e
  simp only [witness,Bool.and_eq_true,beq_iff_eq] at q
  refine ⟨p,?_,by omega,?_,f⟩
  · have j := finalVisit u w q.2
    rw [beacon,run_add,show site n+17=site n+↑(17:Nat) from rfl,
      show site n+18=site n+↑(18:Nat) from rfl,j 17,j 18]
    exact q.1.2
  have j := Rounds.path u w (show 7≤11 by decide)
  rw [show 11*k+31-24=11*k+7 by omega,run_add,
    show site n+10=site n+↑(10:Nat) from rfl,j 10]
  exact q.1.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
