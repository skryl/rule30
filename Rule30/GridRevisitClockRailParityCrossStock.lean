import Rule30.GridRevisitClockRailParityCrossRegister

/-!
An infinite supply of 4,275-ray commands. Finite changes in the
command stream induce only finite changes in the row. A repeating
program suffix yields a fixed periodic exterior shared by the inputs.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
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

namespace Cell

variable (c : Cell) {x y : Tape} {n : Nat}

theorem sameField (b : Bool) (h : ∀r<n,x r=y r) :
    ∀r<n+c.size,c.field b x r=c.field b y r := by
  have a := Flip.Reset.joinLocal (Counter.fillLocalMany h c.after) (c.second b).testBit c.length
  have z := Flip.Reset.joinLocal (Counter.fillLocalMany a c.before) c.first.testBit c.width
  intro r l
  exact z r (by unfold size at l;omega)

theorem far (b : Bool) (x : Tape) (r : Nat) (l : 2*c.shift≤r) :
    c.field b x (c.size+r)=steps x c.shift r := by
  have a (i : Nat) (h : 2*c.after.length≤i) :
      c.line b (fillTrace c.after x) (c.length+i)=steps x c.after.length i :=
    (congrFun (Rec.tail (c.second b).testBit (fillTrace c.after x) c.length) i).trans
      (Counter.farFill _ _ _ h)
  unfold shift at l
  rw [field,size,Rec.concat,if_neg (by omega),show c.width+c.length+r-c.width=c.length+r by omega,
    Counter.farFill _ _ _ (by omega),shift,Nat.add_comm c.before.length,steps_add]
  exact Rail.shifted a _ _ (by omega)

end Cell

namespace Register

abbrev Program := Nat → Op

def roll (f : Program) (r : Nat) : Nat → Tape
  | 0 => fun _ => false
  | k+1 => (f r).slot (roll f (r+1) k)

def load (f : Program) (r : Nat) : Tape := fun i => roll f r (i+1) i

variable {x y : Tape} {n j k : Nat} {f g : Program}

theorem Op.same (o : Op) (h : ∀i<n,x i=y i) :
    ∀i<n+4275,o.slot x i=o.slot y i :=
  Pass.cell.sameField o.inc (Drain.cell.sameField o.dec h)

theorem Op.far (o : Op) (x : Tape) (r : Nat) (l : 1034≤r) :
    o.slot x (4275+r)=steps x 517 r := by
  have a : ∀i,606≤i → Drain.cell.field o.dec x (2485+i)=steps x 303 i :=
    Drain.cell.far o.dec x
  rw [Op.slot,show 4275+r=Pass.cell.size+(2485+r) by rw [show Pass.cell.size=1790 by rfl];omega,
    Pass.cell.far _ _ _ (by change 2*214≤_;omega),show (517:Nat)=303+214 by rfl,steps_add]
  exact Rail.shifted a 214 r (by omega)

theorem stable (f : Program) (r k m i : Nat) (l : i<k) (h : k≤m) :
    roll f r k i=roll f r m i := by
  induction k generalizing m r i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact (f r).same (n:=k) (fun u hu => ih _ _ _ hu (by omega)) _ (by omega)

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

theorem distance (f : Program) (j k i : Nat) (h : 1034*k≤i) :
    load f j (4275*k+i)=steps (load f (j+k)) (517*k) i := by
  induction k generalizing j i with
  | zero => simp [steps]
  | succ k ih =>
    rw [show 4275*(k+1)+i=4275+(4275*k+i) by omega,first f j,Op.far _ _ _ (by omega),
      show 517*(k+1)=517*k+517 by omega,steps_add,show j+(k+1)=j+1+k by omega]
    exact Rail.shifted (m:=1034*k) (ih (j+1)) 517 _ (by omega)

theorem patch (e : ∀j≥k,f j=g j) (i : Nat) (h : 5309*k≤i) :
    load f 0 i=load g 0 i := by
  have a : load f (0+k)=load g (0+k) := equal (fun _ => e _ (by omega))
  rw [show i=4275*k+(i-4275*k) by omega,distance _ _ _ _ (by omega),a,
    distance _ _ _ _ (by omega)]

theorem period (pos : 0<k) (cycle : ∀i,f (j+k+i)=f (j+i)) :
    ∃ b p,0<p ∧ b+p≤2^(5309*k) ∧ Repeats (load f j) b p := by
  have t : load f (j+k)=load f j := equal cycle
  rw [show 5309*k=4275*k+2*(517*k) by omega]
  apply Rec.recurrence (by omega)
  intro i h
  rw [distance _ _ _ _ (by omega),t]

end Register

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
