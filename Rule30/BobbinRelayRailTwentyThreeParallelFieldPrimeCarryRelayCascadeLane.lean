import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadePatch

/-!
Place standard signed instructions at their physical widths,
then a latch and test between consecutive blocks. Moving the
bookkeeping boundary past each latch gives exactly the trace used
in the execution proof.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def line (r : α → Bool) : Block α → Tape → Tape
  | [] => id
  | h::w => fun s => Motion.record h.1 (bit r h) (line r w s)

def lane (r : α → Bool) (p : Point) : Program α → Tape → Tape
  | [] => id
  | w::v => fun s =>
    line r w (tape latch (stock (p.fee w) (lane r (p.advance w) v s)))

theorem regroup (r : α → Bool) (w : Block α) (s : Tape) :
    line r w (tape latch s)=tape latch (block r w s) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [line,block,ih,shift]

theorem grouped (r : α → Bool) (p : Point) (v : Program α) (s : Tape) :
    lane r p v (tape latch s)=tape latch (path r p v s) := by
  induction v generalizing p with
  | nil => rfl
  | cons w v ih =>
    simp only [lane,path,Point.step,ih,regroup]

theorem Patch.row (w : Block α) : Patch (fun r => line r w) (5850*w.length) := by
  induction w with
  | nil => exact Patch.empty
  | cons h w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (Patch.instruction h).link ih

theorem Patch.all (p : Point) (v : Program α) :
    Patch (fun r => lane r p v) ((finish p v).wall-p.wall) := by
  induction v generalizing p with
  | nil =>
    rw [finish,Nat.sub_self]
    exact Patch.empty
  | cons w v ih =>
    have l := (Point.cost (p.advance w) v).2
    have e : (p.advance w).wall=p.wall+240+5850*w.length+width (p.fee w) := rfl
    rw [finish,show (finish (p.advance w) v).wall-p.wall=
      5850*w.length+(240+(width (p.fee w)+
        ((finish (p.advance w) v).wall-(p.advance w).wall))) by omega]
    exact (Patch.row w).link ((Patch.plate latch).link
      ((Patch.check (p.fee w)).link (ih (p.advance w))))

theorem literal (r : α → Bool) (w : Block α) (s : Tape) (j : Nat) (l : j<w.length) :
    fillTrace Switch.two (line r w s) (5850*j+1323)=Positive.load r w[j].2 := by
  induction w generalizing j with
  | nil => simp at l
  | cons h w ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,line,List.getElem_cons_zero]
      exact (Motion.single h.1 (bit r h) (line r w s) 1323 (by decide)).trans (if_pos rfl)
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm (5850*j),Nat.add_assoc,List.getElem_cons_succ,line]
      exact (congrFun (Motion.after h.1 (bit r h) (line r w s)) (5850*j+1323)).trans
        (ih j (Nat.lt_of_succ_lt_succ l))

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
