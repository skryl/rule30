import Rule30.TransitSingleClock

/-!
Two raw readings at the same physical site suffice on the high
counter. An unequal pair first appears when the rightmost changed
cell reaches that site. Keeping only falling pairs still detects
all positive inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single
open Ruler

def Change (x : Row) (t : Nat) := bit x t ≠ bit x (t+8)
def Drop (x : Row) (t : Nat) := bit x t=true ∧ bit x (t+8)=false
def FirstChange (x : Row) (d : Nat) :=
  Change x d ∧ ∀ t<d, ¬Change x t

theorem silent (t : Nat) : ¬Change base t := by
  rw [Change,period]
  simp

theorem Drop.change {x : Row} {t : Nat} (h : Drop x t) : Change x t := by
  rw [Change,h.1,h.2]
  decide

theorem travel {x : Row} {d : Nat} (h : Rightmost x base (-1-↑d)) :
    FirstChange x d := by
  have before (t : Nat) (ht : t<d+8) : bit x t=bit base t := (h.after t).2 _ (by omega)
  have atD : bit x (d+8) ≠ bit base (d+8) := by
    have e := h.after (d+8)
    rw [show (-1:Int)-↑d+↑(d+8:Nat)=7 by omega] at e
    exact e.1
  refine ⟨?_,?_⟩
  · rw [period] at atD
    rw [Change,before _ (by omega)]
    exact Ne.symm atD
  intro t ht
  rw [Change,before _ (by omega),before _ (by omega),period]
  simp

/-- Start time of the first unequal pair. The reporting tick is
eight later, exactly seven ticks after crossing physical site 0. -/
theorem first (i m : Nat) :
    FirstChange (group (2^i*(2*m+1))) (lag i-1) := by
  apply travel
  have z := lag.arrive i
  have a := (lag.bounds i).1
  rw [show (-1:Int)-↑(lag i-1:Nat)=ray i by omega]
  exact group.edge i m

private theorem frozen {x : Row} {j : Int} {d : Nat}
    (h : ∀ t≥d, run x t j=true) (k : Nat) :
    ∀ t≥d, run x t (j-2*↑k)=true := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let i := j-2*↑k
    have off (t : Nat) (ht : d≤t) : run x t (i-1)=false := by
      have z := ih (t+1) (by omega)
      rw [run,step,localRule,ih t ht,Bool.true_or,Bool.xor_true] at z
      exact (show ∀ b : Bool, (!b)=true → b=false by decide) _ z
    intro t ht
    have z := off (t+1) (by omega)
    rw [run,step,show i-1+1=i by omega,localRule,show run x t i=true from ih t ht,
      Bool.or_true,Bool.xor_true] at z
    rw [show j-2*↑(k+1:Nat)=i-1-1 by unfold i;omega]
    exact (show ∀ b : Bool, (!b)=false → b=true by decide) _ z

private theorem shifted (n t : Nat) (j : Int) :
    run (group n) t j=run base (8192*n+t) (j+↑(8192*n:Nat)) := by
  have e := congrFun (Ruler.add base (8192*n) t) (j-t)
  simp only [frame,show j-↑t+↑(8192*n+t:Nat)=j+↑(8192*n:Nat) by omega,
    Int.sub_add_cancel] at e
  rw [group,snap,show 512*(16*n)=8192*n by omega]
  exact e.symm

/-- A permanent one would freeze the entire western half-line
into alternating values, contradicting the protected left rail. -/
theorem unfrozen (n d : Nat) : ¬∀ t≥d, bit (group n) t=true := by
  intro h
  have u := frozen (x:=group n) (j:=7) (d:=d) h (4096*n+7) (4*d) (by omega)
  rw [shifted,show (7:Int)-2*↑(4096*n+7:Nat)+↑(8192*n:Nat)= -7 by omega,
    stable _ _ (by decide),Watched.wall,show (8192*n+4*d)%4=0 by omega] at u
  exact Bool.false_ne_true u

/-- On missing a low sample, a full high window has been created.
If that window could move forever, the column would freeze. -/
theorem eventual {x : Row} {d : Nat} (h : Rightmost x base (-1-↑d))
    (live : ¬∀ t≥d+1, bit x t=true) : ∃ t, Drop x t := by
  apply Classical.byContradiction
  intro none
  have rise (t : Nat) (a : bit x t=true) : bit x (t+8)=true := by
    cases b : bit x (t+8) with
    | true => rfl
    | false => exact False.elim (none ⟨t,a,b⟩)
  have high : bit x (d+8)=true := by
    have c := (travel h).1
    unfold Change at c
    cases a : bit x d
    · cases b : bit x (d+8)
      · exact False.elim (c (a.trans b.symm))
      rfl
    exact rise d a
  have zero : d%8=4 := by
    have c := (travel h).1
    have e : bit x d=bit base d := (h.after d).2 _ (by omega)
    rw [Change,e,baseline,high] at c
    by_cases z : d%8=4
    · exact z
    simp [z] at c
  apply live
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases early : t≤d+8
    · by_cases eq : t=d+8
      · rwa [eq]
      have e : bit x t=bit base t := (h.after t).2 _ (by omega)
      rw [e,baseline,decide_eq_true (by omega)]
    have a := rise (t-8) (ih _ (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at a

theorem detects (n : Nat) : (∃ t, Drop (group n) t) ↔ 0<n := by
  constructor
  · rintro ⟨t,h⟩
    by_cases z : n=0
    · rw [z,group.base] at h
      exact False.elim (silent _ h.change)
    omega
  intro h
  obtain ⟨i,m,rfl⟩ := decompose _ h
  have z := lag.arrive i
  have a := (lag.bounds i).1
  apply eventual (d:=lag i-1) _ (unfrozen _ _)
  rw [show (-1:Int)-↑(lag i-1:Nat)=ray i by omega]
  exact group.edge i m

theorem unbounded (a : Nat) :
    ∃ n, (∃ t, Drop (group n) t) ∧ ∀ t<a, ¬Drop (group n) t := by
  refine ⟨2^a,(detects _).mpr (Nat.two_pow_pos _),?_⟩
  have e := first a 0
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at e
  have z := (lag.bounds a).1
  exact fun t ht h => e.2 t (by omega) h.change

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall.Single
