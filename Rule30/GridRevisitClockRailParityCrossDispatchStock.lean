import Rule30.GridRevisitClockRailParityCrossDispatch

/-!
Finite prefixes of one stream suffice to initialize every individual raw
cell. A repeated command suffix supplies an eventually periodic stock.
The whole dispatched stock is common for all initial counts.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Dispatch

abbrev Program := Nat → Instr

variable {x y : Tape} {n j k : Nat} {f g : Program}

theorem Instr.same (o : Instr) (h : ∀i<n,x i=y i) :
    ∀i<n+1,o.slot x i=o.slot y i := by
  cases o with
  | unit o => exact fun i hi => o.same h i (by omega)
  | reload k m =>
    have u := Zero.Cycle.copy (Counter.fillLocalMany h (Flip.Reset.pulses (Select.trim k m)))
      3493 Turn.after m
    have v := Flip.Reset.joinLocal u Turn.enter 1254
    have t := Zero.Cycle.undo (Zero.Cycle.copy v 2932 record k) before
    have r := Flip.Reset.joinLocal t (Signal.bits false).testBit 44
    exact fun i hi => Flip.Reset.joinLocal (fillLocal r hot) (Nat.testBit 1) 2 i (by omega)

theorem Instr.far (o : Instr) (s : Tape) (r : Nat) (l : 2*o.cost≤r) :
    o.slot s (o.width+r)=steps s o.cost r := by
  have a : o.valid 1 := by
    cases o with
    | unit p => cases p <;> simp [valid,Op.safe,Op.inc,Op.dec]
    | reload => exact True.intro
  let z := source 1 (o.slot s)
  obtain ⟨h,d⟩ := installed 1 (o.slot s)
  have u := (Instr.step (large 1) h d a).2
  have t := Repeat.before (passes z o.cost) (cut 1+o.width) o.cost
  unfold z at t
  rw [cancel,u,Rec.split,d] at t
  have w := Counter.farFill (trace z (cut 1+o.width) o.cost) s r
  rw [Counter.size] at w
  exact (congrFun t r).trans (w l)

def roll (f : Program) (r : Nat) : Nat → Tape
  | 0 => fun _ => false
  | k+1 => (f r).slot (roll f (r+1) k)

def load (f : Program) (r : Nat) : Tape := fun i => roll f r (i+1) i

theorem stable (f : Program) (r k m i : Nat) (l : i<k) (h : k≤m) :
    roll f r k i=roll f r m i := by
  induction k generalizing m r i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m => exact (f r).same (n:=k) (fun u hu => ih _ _ _ hu (by omega)) _ l

theorem first (f : Program) (r : Nat) : load f r=(f r).slot (load f (r+1)) := by
  funext i
  change roll f r (i+1) i=_
  exact (f r).same (n:=i) (fun k h =>
    (stable f (r+1) (k+1) i k (by omega) h).symm) _ (by omega)

theorem equal (h : ∀i,f (j+i)=g (k+i)) : load f j=load g k := by
  have e (r : Nat) : roll f j r=roll g k r := by
    induction r generalizing j k with
    | zero => rfl
    | succ r ih =>
      rw [roll,roll,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i;exact congrFun (e (i+1)) i

def total (f : Program) (g : Instr → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f g j k + g (f (j+k))

theorem split (f : Program) (g : Instr → Nat) (j k : Nat) :
    total f g j (k+1)=total f g (j+1) k+g (f j) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,total.eq_2 f g (j+1) k,show j+(k+1)=j+1+k by omega]
    omega

abbrev width (f : Program) := total f Instr.width
abbrev cost (f : Program) := total f Instr.cost

theorem distance (f : Program) (j k i : Nat) (h : 2*cost f j k≤i) :
    load f j (width f j k+i)=steps (load f (j+k)) (cost f j k) i := by
  induction k generalizing j i with
  | zero => simp [cost,width,total,steps]
  | succ k ih =>
    unfold cost width at *
    rw [split] at h
    rw [split,split,show total f Instr.width (j+1) k+(f j).width+i=
        (f j).width+(total f Instr.width (j+1) k+i) by omega,
      first f j,Instr.far _ _ _ (by omega),steps_add,show j+(k+1)=j+1+k by omega]
    exact Rail.shifted (m:=2*cost f (j+1) k) (ih (j+1)) (f j).cost _ (by unfold cost;omega)

theorem room (f : Program) (j k : Nat) : cost f j k+k≤width f j k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold width cost at *
    rw [total,total]
    have := (f (j+k)).bounds
    omega

theorem period (pos : 0<k) (cycle : ∀i,f (j+k+i)=f (j+i)) :
    ∃ b p,0<p ∧ b+p≤2^(width f j k+2*cost f j k) ∧ Repeats (load f j) b p := by
  have t : load f (j+k)=load f j := equal cycle
  apply Rec.recurrence (by have := room f j k;omega)
  intro i h
  rw [distance _ _ _ _ h,t]

end Dispatch

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
