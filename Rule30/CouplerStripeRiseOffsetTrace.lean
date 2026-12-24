import Rule30.CouplerStripeRiseOffsetReach

/-! If two rows support unbounded far reads, every eastern
tail of one is an exact time shift of that tail on the other.
The shift can be chosen from an infinite arithmetic progression.
A single shift then works for every future sample on that tail. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Covers (x y : Row) :=
  ∀r : Int,∃a b : Nat,0<b ∧ ∀n : Nat,Shared r x (frame y (a+b*n))

variable {x y : Row} {r : Int} {a : Nat}

theorem alignedTail (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (h : Wide x) (g : Wide y) (r : Int) : ∃a : Nat,Shared r x (frame y a) := by
  obtain ⟨b,e⟩ := (wide p).mp h r
  obtain ⟨t,i,c,u,l⟩ := g r
  obtain ⟨s,v,eq⟩ := (Track.exactClock q _).mp c
  subst t
  have f := (cut (r:=r) q v).mp ⟨i,u,l⟩
  refine ⟨s+b,?_⟩
  rw [←add]
  exact fun j w => (e j w).trans (f.after (tick b) j w).symm

theorem covers (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (h : Wide x) (g : Wide y) : Covers x y := by
  intro r
  obtain ⟨a,f⟩ := alignedTail p q h g r
  let m := (-r).toNat
  refine ⟨a,2^m,Nat.pow_pos (by decide),?_⟩
  intro n
  rw [Nat.add_comm,←add]
  have e : Shared r (frame y (2^m*n)) y :=
    fun j l => recurringRay q m n j (by unfold m;omega)
  exact fun j l => (f j l).trans (e.after (tick a) j l).symm

theorem ray (e : Shared r x (frame y a)) (t : Nat) (i : Int) (l : r≤i) :
    right x t i=right y (tick a+t) i := by
  rw [Switch.Register.add]
  exact e.after t _ l

theorem physical (e : Shared r x (frame y a)) (t : Nat) (i : Int) (l : r≤i-↑t) :
    Rule30.run x t i=Rule30.run y (tick a+t) (i+↑(tick a)) := by
  have b := ray e t (i-↑t) l
  rwa [right,right,show i-↑t+↑t=i by omega,
    show i-↑t+↑(tick a+t:Nat)=i+↑(tick a) by omega] at b

def Trace (x : Row) (r : Int) (t : Nat) (d i : Nat) :=
  right x (t+d) (r+↑i)

theorem shiftedTrace (e : Shared r x (frame y a)) (t : Nat) :
    Trace x r t=Trace y r (tick a+t) := by
  funext d i
  rw [Trace,Trace,Nat.add_assoc]
  exact ray e _ _ (by omega)

theorem Covers.forever (h : Covers x y) (r : Int) (t : Nat) :
    ∃a b : Nat,0<b ∧ ∀n : Nat,Trace x r t=Trace y r (tick (a+b*n)+t) := by
  obtain ⟨u,v,l,f⟩ := h r
  exact ⟨u,v,l,fun n => shiftedTrace (f n) t⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
