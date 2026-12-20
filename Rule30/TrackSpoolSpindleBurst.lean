import Rule30.TrackSpoolSpindleStrip

/-!
A high-phase instruction expands a single live letter into either
one zero or an arbitrary payload P. It processes a header and one
part per payload bit. Each part writes a literal Y byte, a literal
X byte if this Y segment is accepted, and a new control byte for
the following part. Equal tag bits denote vacant slots.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open DoubleRelay.Bobbin
set_option maxHeartbeats 11000000
set_option Elab.async false

abbrev Symbol := Option Bool

def address : Symbol → Symbol → Symbol
  | none,a => a
  | some _,a => a.map Bool.not

def emit : Symbol → Symbol → Symbol
  | none,some false => some false
  | some b,some true => some b
  | _,_ => none

def send (c : Symbol) (live : Bool) : Nat :=
  if live then if c=some true then 0x28ff else 0xe38 else 0x534
def gate (c : Symbol) (live keep : Bool) : Nat :=
  if live then
    if keep then if c=some true then 0x18a else 0xd98
    else match c with
      | none => 0x93c
      | some false => 0x912
      | some true => 0xdf
  else 0x536
def restore (c : Symbol) (live keep : Bool) : Nat :=
  if live then
    if c=some true then 0x4ac
    else if keep then if c=none then 0xa3f else 0x38e
    else 0x1b1
  else 0xac

def first (c a : Symbol) : Nat :=
  if a.isSome then ((emit c a).map record).getD 0x700 else 0
def second (c a : Symbol) (keep : Bool) : Nat :=
  if a.isSome then
    if keep then ((emit c a).map letter).getD (if c=some true then 0 else 16)
    else if a=some true then (if c=some true then 192 else 32) else 0
  else 16
def returned (a : Symbol) := Pass.ink (a.map Bool.not)
def enter (c a : Symbol) := Pass.ink (address c a)

def p (c : Symbol) (live : Bool) : Part :=
  ⟨14,7,send c live,by decide,by unfold send;split <;> first | decide | split <;> decide⟩
def q (c : Symbol) (live keep : Bool) : Part :=
  ⟨13,10,gate c live keep,by decide,by
    cases c with
    | none => cases live <;> cases keep <;> decide
    | some b => cases b <;> cases live <;> cases keep <;> decide⟩
def r (c : Symbol) (live keep : Bool) : Part :=
  ⟨12,7,restore c live keep,by decide,by
    cases c with
    | none => cases live <;> cases keep <;> decide
    | some b => cases b <;> cases live <;> cases keep <;> decide⟩

def parts (c : Symbol) (live keep : Bool) :=
  [p c live,q c live keep,r c live keep]

def Y (x : Row) (j : Int) (c a : Symbol) := Strip x j 12 (first c a)
def Z (x : Row) (j : Int) (c a : Symbol) (keep : Bool) := Strip x j 8 (second c a keep)

def pick (u : Fin 3) : Symbol := [none,some false,some true][u.val]!

theorem picked (a : Symbol) : ∃u,pick u=a := by
  cases a with
  | none => exact ⟨0,rfl⟩
  | some v =>
    cases v
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩

def Correct (c a : Symbol) (keep : Bool) :=
  let l := a.isSome
  enter c a<256 ∧ first c a<4096 ∧ second c a keep<256 ∧
  (∀i : Fin 7,(first c a).testBit i.val=false) ∧
  (∀i : Fin 2,(second c a keep).testBit i.val=false) ∧
  (∀u : Fin 16,(Quotient.Delay.Select.advance
    (2^14*(2^8*u.val+enter c a)+send c l) 7)%4096=first c a) ∧
  (∀u : Fin 8,(Quotient.Delay.Select.advance
    (2^13*(2^12*u.val+first c a)+gate c l keep) 10)%256=second c a keep) ∧
  (∀u : Fin 4,(Quotient.Delay.Select.advance
    (2^12*(2^8*u.val+second c a keep)+restore c l keep) 7)%256=returned a)

instance (c a : Symbol) (keep : Bool) : Decidable (Correct c a keep) := by
  unfold Correct;infer_instance

theorem checked : ∀i j : Fin 3,∀keep : Bool,Correct (pick i) (pick j) keep := by
  decide +kernel

theorem table (c a : Symbol) (keep : Bool) : Correct c a keep := by
  obtain ⟨i,rfl⟩ := picked c
  obtain ⟨j,rfl⟩ := picked a
  exact checked i j keep

def readY (x : Row) (j : Int) : Word :=
  if x (j+8) ^^ x (j+9) then paper x (j+4) 8 else []
def readZ (x : Row) (j : Int) : Word :=
  if x (j+6) ^^ x (j+7) then paper x j 8 else []

def chunk (b : Bool) : Word := Weave.record (some b)
def accept (u : Symbol) (keep : Bool) := if keep then u else none

end Rule30.TrackSpool.Spindle.Burst
