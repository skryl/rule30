import Rule30.TrackChimeFabricSmall

/-! Concrete bounded states for each appendant filter. All parts of
the local circuitry have types with finite covers. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word cursor)
open Divider (Wire slot choose stages)
set_option Elab.async false
set_option maxHeartbeats 400000

instance smallCommand (a : Option Bool → Type) [∀b,Small (a b)] : Small (∀b,a b) := by
  let collapse : a none × a (some false) × a (some true) → ∀b,a b :=
    fun z b => match b with
    | none => z.1
    | some false => z.2.1
    | some true => z.2.2
  refine onto collapse ?_
  intro f
  refine ⟨(f none,f (some false),f (some true)),?_⟩
  funext b
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

instance smallAction (p : CTS.Program) : Small (Divider.Action p) := by
  refine onto (fun z : Fin p.size × Bool × Option Bool => Divider.Action.mk z.1 z.2.1 z.2.2) ?_
  intro a
  exact ⟨(a.k,a.install,a.command),rfl⟩

instance smallFlag : Small Sieve.Flag := by
  refine onto (fun z : Bool × Bool × Bool × Fin 3 × Bool =>
    Sieve.Flag.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ?_
  intro a
  exact ⟨(a.guide,a.seen,a.active,a.label,a.sample),rfl⟩

def inc (n : Nat) (a : Fin (n+1)) (b : Bool) : Fin (n+1) :=
  ⟨(a.val+b.toNat)%(n+1),Nat.mod_lt _ (by omega)⟩

def Oct := Fin 8
instance : Small Oct := by unfold Oct;infer_instance

def zeroDigit : Oct := (0 : Fin 8)
def addDigit (i : Oct) (b : Bool) : Oct := inc 7 i b
def hit (v : Bool) (i : Oct) (b : Bool) := b && decide ((i : Fin 8).val=if v then 3 else 2)

def position (f : Wire) (t : Nat) : Oct := slot f 8 (by decide) t

theorem advanced (f : Wire) (t : Nat) :
    addDigit (position f t) (f t)=position f (t+1) := by
  exact Fin.ext (Divider.localSlot f 8 (by decide) t).symm

theorem selected (f : Wire) (t : Nat) (v : Bool) :
    hit v (position f t) (f t)=choose f 8 (if v then 3 else 2) t := rfl

def Digits : Word → Type
  | [] => Unit
  | _::v => Oct × Digits v

instance (a : Word) : Small (Digits a) := by
  induction a with
  | nil => rw [Digits]; infer_instance
  | cons b w ih => rw [Digits]; infer_instance

def blank : (a : Word) → Digits a
  | [] => ()
  | _::v => (zeroDigit,blank v)

def fill : (a : Word) → Digits a → Bool → Digits a
  | [],_,_ => ()
  | x::v,d,b => (addDigit d.1 b,fill v d.2 (hit x d.1 b))

def visible : (a : Word) → Digits a → Bool → Bool
  | [],_,b => b
  | x::v,d,b => visible v d.2 (hit x d.1 b)

def bank : (a : Word) → Wire → Nat → Digits a
  | [],_,_ => ()
  | x::v,f,t => (position f t,bank v (choose f 8 (if x then 3 else 2)) t)

theorem empty (a : Word) (f : Wire) : bank a f 0=blank a := by
  induction a generalizing f with
  | nil => rfl
  | cons v a ih =>
    simp only [bank,blank,ih]
    rfl

theorem forward (a : Word) (f : Wire) (t : Nat) :
    fill a (bank a f t) (f t)=bank a f (t+1) := by
  induction a generalizing f with
  | nil => rfl
  | cons v a ih => simp only [bank,fill,advanced,selected,ih]

theorem readout (a : Word) (f : Wire) (t : Nat) :
    visible a (bank a f t) (f t)=stages a f t := by
  induction a generalizing f with
  | nil => rfl
  | cons v a ih => simp only [bank,visible,selected,ih,stages]

end Rule30.TrackChime.Fabric
