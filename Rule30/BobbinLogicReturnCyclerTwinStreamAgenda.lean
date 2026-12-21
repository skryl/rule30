import Rule30.BobbinLogicReturnCyclerTwinStreamEvent
import Rule30.BobbinLogicReturnCyclerTwinStreamReserve

/-! Install the test addresses in chronological order, with earlier
events farther right on the queue. The actual decisions are absent
from the installation and come from the evolving bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000

def agenda : Nat → Tape → Template
  | _,[] => .text []
  | n,a::l => .append (agenda (n+1) l) (delay n (event a))

def bits : Word → Tape → Word
  | _,[] => []
  | v,a::l => bit a v :: bits (update v (bit a v)) l

def out (w : Word) := w.flatMap fun b => rotated (quiet b)

theorem rotate (w : Word) : 0::out w=trace w ++ [0] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [out,List.flatMap_cons,←out,rotated,List.append_assoc,List.singleton_append,ih,
      show trace (b::w)=quiet b++trace w from rfl,List.append_assoc]
    rfl

theorem bitsLen (v : Word) (l : Tape) : (bits v l).length=l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => rw [bits,List.length_cons,List.length_cons,ih]

theorem fires (v : Word) (l : Tape) (n : Nat) (w : Word) (h : w.length=n) :
    let rest := bits (evolve v w) l
    Sends (trace w++trace rest) (render v (agenda n l)) (trace w++out rest) [] := by
  induction l generalizing n w with
  | nil =>
    dsimp only [bits]
    exact Sends.empty _
  | cons a l ih =>
    let u := evolve v w
    let b := bit a u
    let z := bits (update u b) l
    have j := ih (n+1) (w++[b]) (by simp [h])
    dsimp only at j ⊢
    rw [extend,traceJoin,show trace [b]=quiet b by
      rw [trace,List.flatMap_cons,List.flatMap_nil,List.append_nil]] at j
    have p := reached n v w h (event a)
    have q := (p.thenRun (eventOK a u)).thenRun (Sends.empty (out z))
    have r := j.join q
    rw [List.append_assoc,List.append_assoc] at r
    exact r

theorem agendaSlots (l : Tape) (n : Nat) : slots (agenda n l)=5*l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [agenda,slots,delaySlots,eventSlots,ih,List.length_cons,Nat.mul_succ]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
