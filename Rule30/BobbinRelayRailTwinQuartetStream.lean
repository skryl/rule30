import Rule30.BobbinRelayRailTwinQuartetPhase

/-!
A one-way supply of clocked commands of varying lengths. The only
parameter determining how to prepare a word is the elapsed time
modulo 15. This remains true on nonperiodic streams.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

structure Card where
  bits : Nat
  span : Nat
  time : Nat
  clock : Trace
  stable : Clocked bits span time clock

def Card.slot (g : Card) (s : Tape) :=
  Rec.concat g.bits.testBit g.span (Repeat.unscan (past g.clock g.time) s)

def Card.raw (g : Card) (r : Nat) :=
  Repeat.unscan (pulse.take (r%15)) g.bits.testBit

def Op.card (g : Op) : Card := ⟨g.bits,g.span,g.time,g.clock,g.clocked⟩

namespace Stream
abbrev Program := Nat → Card

def deck (f : Program) (j r i : Nat) : Bool :=
  if i < (f j).span then (f j).raw r i
  else deck f (j+1) (((f j).time+r)%15) (i-(f j).span)
termination_by i
decreasing_by have := (f j).stable.positive; omega

theorem expose (f : Program) (j r : Nat) :
    deck f j r=Rec.concat ((f j).raw r) (f j).span
      (deck f (j+1) (((f j).time+r)%15)) := by
  funext i
  rw [deck,Rec.concat]

theorem zero (f : Program) (j : Nat) :
    deck f j 0=Rec.concat (f j).bits.testBit (f j).span (deck f (j+1) ((f j).time%15)) :=
  expose f j 0

theorem cell (f : Program) (j i r : Nat) (h : r≤15) :
    Repeat.unscan (pulse.take r) (deck f j 0) i=deck f j (r%15) i := by
  induction i using Nat.strongRecOn generalizing j r with
  | ind i ih =>
    have e := (f j).stable
    rw [zero,expose f j (r%15),Phase.unpack (Phase.part e.steady r),Rec.concat,Rec.concat]
    split
    · rw [Card.raw,Nat.mod_mod]
      exact Phase.first e.steady r h i (by assumption)
    have d : Phase.Prepared (deck f (j+1)) i := fun a ha k hk => ih k hk _ a ha
    have p := e.positive
    rw [show ((f j).time+r%15)%15=((f j).time+r)%15 by omega]
    exact Phase.continueAt d e r h (by omega)

theorem phase (f : Program) (j r : Nat) (h : r≤15) :
    Repeat.unscan (pulse.take r) (deck f j 0)=deck f j (r%15) := by
  funext i
  exact cell f j i r h

theorem stable (f : Program) (j : Nat) : Repeat.unscan pulse (deck f j 0)=deck f j 0 :=
  phase f j 15 (by decide)

theorem prepared (f : Program) (j : Nat) : deck f j 0=(f j).slot (deck f (j+1) 0) := by
  rw [zero,Card.slot,(f j).stable.full,Phase.both,
    Stage.Race.Guard.Stable.repeatable (stable f _),phase _ _ _ (by omega),Nat.mod_mod]

theorem literal (f : Program) (j r : Nat) :
    Window (deck f j r) 0 (f j).span ((f j).raw r) := by
  intro i hi
  rw [Nat.zero_add,expose,Rec.concat,if_pos hi]

theorem after (f : Program) (j r : Nat) :
    drop (deck f j r) (f j).span=deck f (j+1) (((f j).time+r)%15) := by
  rw [expose,Rec.tail]

theorem same {f g : Program} {j k : Nat} (e : ∀m,f (j+m)=g (k+m)) (r : Nat) :
    deck f j r=deck g k r := by
  funext i
  induction i using Nat.strongRecOn generalizing j k r with
  | ind i ih =>
    have h : f j=g k := e 0
    conv => lhs; rw [deck]
    conv => rhs; rw [deck]
    rw [h]
    split
    · rfl
    have p := (g k).stable.positive
    apply ih _ (by omega)
    intro m
    rw [Nat.add_assoc,Nat.add_assoc k,e]

end Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
