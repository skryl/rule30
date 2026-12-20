import Rule30.TrackSpoolSpindleBurstCommand

/-!
After an accepted high-phase Z byte the stock recovers a carrier.
Each further operation can serialize the header or one payload bit,
passing or deleting it on read, and return that same carrier. A silent
operation preserves the carrier without emitting a valid tag.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter printed)
open DoubleRelay.Bobbin
open Burst (Symbol)
set_option maxHeartbeats 20000000
set_option Elab.async false

abbrev Token := Option Symbol
abbrev Op := Token × Bool

def claim : Token → Symbol → Symbol
  | none,_ => none
  | some c,a => Burst.emit c a

def book (c : Token) (live : Bool) : Nat :=
  if live then
    match c with
    | none => 0x14d3
    | some none => 0x8ff
    | some (some b) => Burst.send (some b) true
  else Burst.send none false

def latch (c : Token) (live keep : Bool) : Nat :=
  if live then
    match c with
    | none => 7542
    | some v => Burst.gate v true keep
  else Burst.gate none false false

def rewind (c : Token) (live keep : Bool) : Nat :=
  if live then
    match c with
    | none => 0x1b1
    | some v => Burst.restore v true keep
  else Burst.restore none false false

def first (c : Token) (a : Symbol) : Nat :=
  match c with
  | none => if a=some true then 768 else 0
  | some v => Burst.first v a
def second (c : Token) (a : Symbol) (keep : Bool) : Nat :=
  match c with
  | none => Burst.second none a false
  | some v => Burst.second v a keep

def choice (i : Fin 4) : Token := [none,some none,some (some false),some (some true)][i.val]!

theorem chosen (c : Token) : ∃i,choice i=c := by
  cases c with
  | none => exact ⟨0,rfl⟩
  | some k =>
    cases k with
    | none => exact ⟨1,rfl⟩
    | some b =>
      cases b
      · exact ⟨2,rfl⟩
      exact ⟨3,rfl⟩

theorem bounds (c : Token) (live keep : Bool) :
    book c live<2^14 ∧ latch c live keep<2^13 ∧ rewind c live keep<2^12 := by
  obtain ⟨i,rfl⟩ := chosen c
  exact (by decide : ∀i,∀l k : Bool,book (choice i) l<2^14 ∧
    latch (choice i) l k<2^13 ∧ rewind (choice i) l k<2^12) i live keep

def p (c : Token) (live : Bool) : Part :=
  ⟨14,7,book c live,by decide,(bounds c live false).1⟩
def q (c : Token) (live keep : Bool) : Part :=
  ⟨13,10,latch c live keep,by decide,(bounds c live keep).2.1⟩
def r (c : Token) (live keep : Bool) : Part :=
  ⟨12,7,rewind c live keep,by decide,(bounds c live keep).2.2⟩

def parts (live : Bool) (o : Op) := [p o.1 live,q o.1 live o.2,r o.1 live o.2]

def Correct (c : Token) (a : Symbol) (keep : Bool) :=
  let l := a.isSome
  let y := first c a
  let z := second c a keep
  Burst.returned a<256 ∧ y<4096 ∧ z<256 ∧
  (∀i : Fin 7,y.testBit i.val=false) ∧
  (∀i : Fin 2,z.testBit i.val=false) ∧
  (∀u : Fin 16,(Quotient.Delay.Select.advance
    (2^14*(2^8*u.val+Burst.returned a)+book c l) 7)%4096=y) ∧
  (∀u : Fin 8,(Quotient.Delay.Select.advance
    (2^13*(2^12*u.val+y)+latch c l keep) 10)%256=z) ∧
  (∀u : Fin 4,(Quotient.Delay.Select.advance
    (2^12*(2^8*u.val+z)+rewind c l keep) 7)%256=Burst.returned a) ∧
  (if y.testBit 8 ^^ y.testBit 9
    then List.ofFn (fun f : Fin 12 => y.testBit (11-f.val)) else [])=
    printed output (claim c a) ∧
  (if z.testBit 6 ^^ z.testBit 7
    then List.ofFn (fun f : Fin 8 => z.testBit (7-f.val)) else [])=
    printed input (Burst.accept (claim c a) keep)

instance (c : Token) (a : Symbol) (keep : Bool) : Decidable (Correct c a keep) := by
  unfold Correct
  infer_instance

theorem checked : ∀i j,∀keep : Bool,Correct (choice i) (Burst.pick j) keep := by
  decide +kernel

theorem table (c : Token) (a : Symbol) (keep : Bool) : Correct c a keep := by
  obtain ⟨i,rfl⟩ := chosen c
  obtain ⟨j,rfl⟩ := Burst.picked a
  exact checked i j keep

end Rule30.TrackSpool.Spindle.Reel
