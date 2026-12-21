import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateSeries

/-!
Every table block passes the shift through to the following literal inputs. Its cells are independent of all operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

theorem patch (f : Nat → Bool) (j : Nat) :
    Cascade.Patch (α:=α) (fun _ => stock f j) (space j) := by
  constructor
  · intro i h
    obtain ⟨a,e⟩ := Flag.constant (α:=α) (fillTrace Switch.two (stock f j Switch.zero) i)
    exact ⟨a,fun r s => (fillLocalMany ((size f j).same s Switch.zero) Switch.two i h).trans (e r)⟩
  intro r s
  have d : drop (stock f j s) (cover j)=tape (emit (f 0)) s :=
    ((Flag.tiles clear).thenDo (shield f j)).endAt _
  funext k
  rw [drop,space,Nat.add_assoc,Motion.far _ _ _ (by omega),d,Switch.shifted]
  have h := Switch.load_tail (emit (f 0)) (fillTrace Switch.two s)
  rw [emit_size] at h
  exact congrFun h k

def lane (r : α → Bool) (p : Cascade.Point) : Series α → Tape → Tape
  | [] => id
  | w::v => fun s =>
    Cascade.line r w.ops
      (tape latch (stock w.table (p.fee w.ops) (lane r (w.advance p) v s)))

theorem grouped (r : α → Bool) (p : Cascade.Point) (v : Series α) (s : Tape) :
    lane r p v (tape latch s)=tape latch (path r p v s) := by
  induction v generalizing p with
  | nil => rfl
  | cons w v ih =>
    simp only [lane,path,Instruction.tapeAt,ih,Cascade.regroup]

theorem lane_append (r : α → Bool) (p : Cascade.Point) (u v : Series α) (s : Tape) :
    lane r p (u++v) s=lane r p u (lane r (finish p u) v s) := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih => simp only [List.cons_append,lane,finish,ih]

theorem all (p : Cascade.Point) (v : Series α) :
    Cascade.Patch (fun r => lane r p v) ((finish p v).wall-p.wall) := by
  induction v generalizing p with
  | nil =>
    rw [finish,Nat.sub_self]
    exact Cascade.Patch.empty
  | cons w v ih =>
    have l := (cost (w.advance p) v).2
    have e : (w.advance p).wall=p.wall+240+5850*w.ops.length+space (p.fee w.ops) := rfl
    rw [finish,show (finish (w.advance p) v).wall-p.wall=
      5850*w.ops.length+(240+(space (p.fee w.ops)+
        ((finish (w.advance p) v).wall-(w.advance p).wall))) by omega]
    exact (Cascade.Patch.row w.ops).link ((Cascade.Patch.plate latch).link
      ((patch w.table (p.fee w.ops)).link (ih (w.advance p))))

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
