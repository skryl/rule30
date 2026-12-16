import Rule30.DoubleRelayBobbinScriptDeckMoves

/-! The two physical copies of a script survive arbitrary counter operations. A read advances both copies and a rewind restores both from their original bits. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

open Track.Script (encode padded exclusive parity consume consumeFrom)
variable {Q : Type} {u : Bank} {side : Bool} {bs cs : List Bool}

/-- Reading the slots in order recovers an immutable word and a changing
word. Register cells can be interleaved anywhere. -/
inductive Tape (side : Bool) : Bank → List Bool → List Bool → Prop
  | nil : Tape side [] [] []
  | reg {u bs cs} (a : Option Axis) : Tape side u bs cs → Tape side (.reg a :: u) bs cs
  | bit {u bs cs} (r t : Bool) : Tape side u bs cs →
      Tape side (.bit side r t :: u) (r::bs) (t::cs)

theorem Tape.marks (h : Tape side u bs cs) :
    Deck.marks none u=(cs.filter id).length := by
  induction h with
  | nil => rfl
  | reg a h ih => rw [marks_cons,ih];simp [hit]
  | bit r t h ih => rw [marks_cons,ih,List.filter_cons];cases t <;> simp [hit]

theorem Tape.signal (h : Tape side u bs cs) (q : Bool) :
    finishBit none q u=Track.Script.parity q cs := by
  induction h generalizing q with
  | nil => rfl
  | reg a h ih => rw [finishBit,show hit none (.reg a)=false from rfl,Bool.xor_false,ih]
  | bit r t h ih => rw [finishBit,hit,ih,Track.Script.parity]

theorem Tape.inc (h : Tape side u bs cs) (d : Axis) (r : Q) :
    Tape side (rewrite (.inc d r) u) bs cs := by
  induction h with
  | nil => exact .nil
  | reg a h ih =>
    rw [rewrite,List.flatMap_cons,change,duplicate,←rewrite]
    split
    · exact .reg _ (.reg _ ih)
    exact .reg _ ih
  | bit r t h ih => exact .bit _ _ ih

theorem Tape.rewind (h : Tape side u bs cs) (r : Q) :
    Tape side (rewrite (.rewind r) u) bs bs := by
  induction h with
  | nil => exact .nil
  | reg a h ih => exact .reg _ ih
  | bit r t h ih => exact .bit _ _ ih

theorem Tape.dec (h : Tape side u bs cs) (d : Axis) (q : Bool) :
    Tape side (scan (some d) q u) bs cs := by
  induction h generalizing q with
  | nil => exact .nil
  | reg a h ih =>
    rw [scan,sift]
    split <;> exact .reg _ (ih _)
  | bit r t h ih => exact .bit _ _ (ih _)

theorem Tape.read (h : Tape side u bs cs) (q b : Bool) :
    Tape side ((scan none q u).map (adjust none b)) bs
      ((exclusive q cs).map (fun t => if side then b ^^ t else t)) := by
  induction h generalizing q with
  | nil => exact .nil
  | reg a h ih =>
    rw [scan,show hit none (.reg a)=false from rfl,Bool.xor_false]
    exact .reg _ (ih _)
  | bit r t h ih =>
    rw [scan,hit,sift,show ((q ^^ t) ^^ t)=q by cases q <;> cases t <;> rfl]
    cases side <;> exact .bit _ _ (ih _)

theorem silent (n : Nat) :
    exclusive false (padded n [])=padded n [] ∧
    Track.Script.parity false (padded n [])=false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [padded,List.replicate_succ,List.cons_append,exclusive,Track.Script.parity,
      Bool.false_xor,←padded]
    exact ⟨congrArg (List.cons _) ih.1,ih.2⟩

theorem Tape.one (h : Tape side u bs cs) (n : Nat) (t : List Bool) (e : cs=padded n t) :
    odd (Deck.marks none u)=t.headD false := by
  rw [←Bool.false_xor (odd _),←Deck.parity,h.signal,e]
  cases t with
  | cons b t => exact (consume n b t).2
  | nil => exact (silent n).2

def consumed (n : Nat) (t : List Bool) := if t.isEmpty then n else n+1

theorem Tape.pop {t : List Bool} {n : Nat} (h : Tape side u bs (padded n t)) :
    let b := t.headD false
    Tape side ((scan none (side && b) u).map (adjust none b)) bs
      (padded (consumed n t) t.tail) := by
  dsimp only
  have k := h.read (side && t.headD false) (t.headD false)
  cases t with
  | nil =>
    cases side <;> simpa [consumed,(silent n).1] using k
  | cons b t =>
    cases side
    · simpa [consumed,(consume n b t).1] using k
    simpa [consumed,(consumeFrom b n b t).1] using k

end Rule30.DoubleRelay.Bobbin.Script.Deck
