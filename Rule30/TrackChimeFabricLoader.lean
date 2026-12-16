import Rule30.TrackChimeFabricRegister

/-! The literal initialization prefix has two finite counters per ray.
Each receive cell has a fixed type, independent of input length. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word cursor)
open Divider (Wire Part Bus)
set_option Elab.async false
set_option maxHeartbeats 400000

instance : Small Part := by
  refine ⟨[.halve,.skip,.data false,.data true],fun x => ?_⟩
  cases x with
  | halve => simp
  | skip => simp
  | data b => cases b <;> simp

abbrev Counter := Fin 2 × Fin 77 × Oct
abbrev Pair := Option Part × Option Part

def zero : Counter := (0,0,zeroDigit)
def advance (c : Counter) (b : Bool) : Counter :=
  (inc 1 c.1 b,⟨min 76 (c.2.1.val+b.toNat),by omega⟩,addDigit c.2.2 b)

def pulse (o : Option Part) (c : Counter) (b : Bool) : Bool :=
  match o with
  | none => b
  | some .halve => b && decide (c.1.val=0)
  | some .skip => b && decide (c.2.1.val=76)
  | some (.data v) => hit v c.2.2 b

def sectionAt (f : Wire) (t : Nat) : Counter :=
  (Divider.slot f 2 (by decide) t,Divider.counter f t,position f t)

def byPart (o : Option Part) (f : Wire) : Wire :=
  match o with
  | none => f
  | some a => Divider.applyPart f a

theorem startCounter (f : Wire) : sectionAt f 0=zero := rfl

theorem timer (f : Wire) (t : Nat) :
    advance (sectionAt f t) (f t)=sectionAt f (t+1) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (advanced f t))
  · exact (Divider.localSlot f 2 (by decide) t).symm
  exact (Divider.saturates f t).symm

theorem passed (o : Option Part) (f : Wire) (t : Nat) :
    pulse o (sectionAt f t) (f t)=byPart o f t := by
  cases o with
  | none => rfl
  | some p =>
    cases p with
    | halve => rfl
    | skip => exact (Divider.release f t).symm
    | data v => rfl

def lay (xs : List Part) (u : Nat) : Pair := (xs[2*u]?,xs[2*u+1]?)

def partialWire (xs : List Part) (u : Nat) := Divider.assemble (xs.take (2*u))

theorem extendWire (xs : List Part) (i : Nat) :
    Divider.assemble (xs.take (i+1))=byPart xs[i]? (Divider.assemble (xs.take i)) := by
  rw [List.take_succ,Divider.assemble,List.foldl_append]
  cases xs[i]? <;> rfl

theorem two (xs : List Part) (u : Nat) :
    partialWire xs (u+1)=byPart (lay xs u).2 (byPart (lay xs u).1 (partialWire xs u)) := by
  rw [partialWire,show 2*(u+1)=2*u+1+1 by omega,extendWire,extendWire]
  rfl

variable (p : CTS.Program) (w : Word)

def input (u : Nat) : Bus p :=
  if u<Divider.origin p w then
    ⟨partialWire (Divider.parts p w) u,fun _ => cursor p 0⟩
  else Divider.link p w (Divider.origin p w) (Divider.feed p w) (u-Divider.origin p w)

theorem early {u : Nat} (l : u≤Divider.origin p w) :
    input p w u=⟨partialWire (Divider.parts p w) u,fun _ => cursor p 0⟩ := by
  by_cases b : u<Divider.origin p w
  · rw [input,if_pos b]
  have f : u=Divider.origin p w := by omega
  subst u
  rw [input,if_neg (by omega),Nat.sub_self,Divider.link,partialWire,
    List.take_of_length_le (Divider.capacity p w)]
  rfl

theorem late (j : Nat) :
    input p w (Divider.origin p w+j)=Divider.link p w (Divider.origin p w) (Divider.feed p w) j := by
  rw [input,if_neg (by omega),Nat.add_sub_cancel_left]

theorem worldInput (n : Nat) : port (input p w 0) n=(true,cursor p 0) := by
  rw [early p w (Nat.zero_le _)]
  rfl

end Rule30.TrackChime.Fabric
