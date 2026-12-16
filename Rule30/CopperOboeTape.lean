import Rule30.CopperOboeJob

/-! The actual Script compiler preserves equal tape lengths on the two counter orders, including all instructions of the arbitrary target and its boot chain. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Script (PC)
open Track.Mirror (variablePart block packet)

namespace Job
variable (z : Job)

def cells (v : Bool) := Track.Latch.Script.cells z.built.code (z.start v)
def word (v : Bool) := Track.Latch.Script.word z.built.code (z.start v)
def tape (v : Bool) := Weave.input (z.word v)
def fixed (side : Bool) :=
  (Script.Deck.digits .Z 0 ++ Script.Deck.slots side
    (Track.Script.encode (Script.tape z.built.code))).map (Script.Deck.Cell.plain PC.seek)
def variableBank (v : Bool) :=
  variablePart (Verse.left z.r z.big v) (Verse.right z.r z.big v)
def divider := Y::(z.fixed false ++ [.seam PC.seek,X])

theorem bank (side v : Bool) :
    ((Script.Deck.bank side (Script.initial z.built.code (z.start v))).map
      (Script.Deck.Cell.plain PC.seek))=X::(z.variableBank v ++ Y::z.fixed side) := by
  let x := Verse.left z.r z.big v
  let y := Verse.right z.r z.big v
  have e : List.replicate (2^x) X=X::List.replicate (extra x) X := by
    rw [←List.replicate_succ,extra,Nat.sub_add_cancel (Nat.two_pow_pos x)]
  have h : List.replicate (2^y) Y=List.replicate (extra y) Y++[Y] := by
    rw [←List.replicate_succ',extra,Nat.sub_add_cancel (Nat.two_pow_pos y)]
  change ((Script.Deck.digits .X x ++ Script.Deck.digits .Y y ++
    Script.Deck.digits .Z 0 ++ Script.Deck.slots side (Track.Script.encode (Script.tape z.built.code))).map
      (Script.Deck.Cell.plain PC.seek))=_
  rw [List.append_assoc _ (Script.Deck.digits .Z 0),List.map_append,List.map_append,
    Script.Deck.digits,Script.Deck.digits,List.map_replicate,List.map_replicate]
  change List.replicate (2^x) X ++ List.replicate (2^y) Y ++ z.fixed side=_
  rw [e,h,variableBank,variablePart]
  simp only [List.cons_append,List.append_assoc,List.nil_append]
  rfl

theorem form (v : Bool) :
    z.cells v=X::(z.variableBank v ++ z.divider ++ z.variableBank v ++ Y::z.fixed true) := by
  change ((Script.Deck.bank false (Script.initial z.built.code (z.start v))).map
      (Script.Deck.Cell.plain PC.seek)) ++ Script.Deck.Cell.seam PC.seek ::
    ((Script.Deck.bank true (Script.initial z.built.code (z.start v))).map
      (Script.Deck.Cell.plain PC.seek))=_
  rw [z.bank,z.bank,divider]
  simp only [List.cons_append,List.append_assoc,List.nil_append]

theorem parts (v : Bool) :
    z.tape v=Track.Mirror.lead ++ (z.variableBank v).flatMap packet ++ z.divider.flatMap packet ++
      (z.variableBank v).flatMap packet ++
      ((Y::z.fixed true).flatMap packet ++ Weave.input (block .last)) := by
  change Weave.input (Track.Latch.input alphabet controller (z.cells v))=_
  rw [z.form,Track.Mirror.expand]
  simp only [List.flatMap_append,List.append_assoc]

theorem same (v : Bool) :
    ((z.variableBank v).flatMap packet).length=((z.variableBank true).flatMap packet).length := by
  simp only [variableBank,variablePart,List.flatMap_append,Track.Mirror.repeats,
    List.length_append,Track.Mirror.copy_length,Track.Mirror.directed.1]
  cases v <;> simp [Verse.left,Verse.right,Nat.add_comm]

theorem uniform (v : Bool) : (z.word v).length=(z.word true).length := by
  have e : (z.tape v).length=(z.tape true).length := by
    rw [z.parts,z.parts]
    simp only [List.length_append,z.same v]
  rw [tape,tape,Weave.length,Weave.length] at e
  omega

end Job

end Rule30.Copper.Oboe
