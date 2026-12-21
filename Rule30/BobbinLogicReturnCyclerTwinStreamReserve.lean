import Rule30.BobbinLogicReturnCyclerTwinStreamPorts

/-! Each retained bank has one pair of scheduled connectors per
update. A complete test can wait in this form. Its operands update
even before the test becomes active. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

def evolve (v w : Word) := w.foldl update v

theorem extend (v w : Word) (b : Bool) : evolve v (w++[b])=update (evolve v w) b := by
  rw [evolve,List.foldl_append]
  rfl

def reserve : Nat → Template
  | 0 => .copy
  | n+1 => .append (.append (.text (timer n front)) (reserve n)) (.text (timer n back))

def delay (n : Nat) : Template → Template
  | .copy => reserve n
  | .text u => .text (timer n u)
  | .append l r => .append (delay n l) (delay n r)

theorem evolving (n : Nat) (v w : Word) (l : w.length=n) :
    Sends (trace w) (render v (reserve n)) (trace w) (bank (evolve v w)) := by
  induction n generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp l]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,b,y,rfl,j⟩ := divide w n (by omega)
    rw [List.length_append,List.length_cons] at l
    have k := ((service n front x j).join (ih x j)).join (service n back x j)
    rw [show y=[] from List.length_eq_zero_iff.mp (by omega),extend,traceJoin]
    have z : trace [b]=quiet b := by rw [trace,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [z]
    exact k.thenRun (act b _)

theorem reached (n : Nat) (v w : Word) (l : w.length=n) (t : Template) :
    Sends (trace w) (render v (delay n t)) (trace w) (render (evolve v w) t) := by
  induction t with
  | copy => exact evolving n v w l
  | text u => exact service n u w l
  | append _ _ i j => exact i.join j

theorem reserveSlots (n : Nat) : slots (reserve n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (show 0+slots (reserve n)+0=1 by omega)

theorem delaySlots (n : Nat) (t : Template) : slots (delay n t)=slots t := by
  induction t with
  | copy => exact reserveSlots _
  | text => rfl
  | append _ _ i j => rw [delay,slots,i,j,slots]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
