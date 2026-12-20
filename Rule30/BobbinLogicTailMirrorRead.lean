import Rule30.BobbinLogicTailMirrorRelease

/-! On the released branch the next two ordinary sweeps consume
the generated age in front of every marker. The age adds to the
cursor each time, so every marker sees its own multiple of the age. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
set_option Elab.async false

def rising (n : Nat) (d : Digit) : Tape :=
  List.replicate n 3 ++ [if d=0 then 1 else 2]

def value (p d : Digit) : Digit := if d=0 then p+2 else p+1

def watch (n : Nat) (p : Digit) : Tape → State
  | [] => ⟨p,[]⟩
  | d::w => pre [value (p+phase n) d] (watch n (p+phase n) w)

variable {w : Tape} {d : Digit}

theorem first (h : West d) (n : Nat) : send 1 (tagAt n d)=⟨1,rising n d⟩ := by
  induction n with
  | zero => rcases h with rfl|rfl <;> rfl
  | succ n ih =>
    have a : tagAt (n+1) d=1::tagAt n d := by rw [tagAt,List.replicate_succ];rfl
    have b : rising (n+1) d=3::rising n d := by rw [rising,List.replicate_succ];rfl
    rw [a,b,send.cons]
    exact congrArg (pre [3]) ih

theorem signal (h : Over West w) (n : Nat) :
    send 1 (memory n w)=⟨1,w.flatMap (rising n)⟩ := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [memory,List.flatMap_cons,←memory,send.append,first (h d (List.mem_cons_self ..))]
    exact congrArg (pre _) (ih (fun i t => h i (List.mem_cons_of_mem _ t)))

theorem addAge (v : Tape) (n : Nat) (p : Digit) :
    send p (List.replicate n 3++v)=send (p+phase n) v := by
  induction n generalizing p with
  | zero => rw [show p+phase 0=p from (show ∀q : Digit,q+phase 0=q by decide) p];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,send.cons]
    change send (p+1) _=_
    rw [ih,phase.add,show p+1+phase n=p+(phase n+1) from
      (show ∀x y : Digit,x+1+y=x+(y+1) by decide) p _]

theorem second (n : Nat) (d p : Digit) :
    send p (rising n d)=⟨p+phase n,[value (p+phase n) d]⟩ := by
  rw [rising,addAge]
  exact (show ∀q i,send q [if i=0 then 1 else 2]=⟨q,[value q i]⟩ by decide) _ _

theorem collected (w : Tape) (n : Nat) (p : Digit) :
    send p (w.flatMap (rising n))=watch n p w := by
  induction w generalizing p with
  | nil => rfl
  | cons d w ih =>
    rw [List.flatMap_cons,send.append,second]
    exact congrArg (pre _) (ih _)

theorem readout (h : Over West w) (n : Nat) :
    turns ⟨1,memory n w⟩ 2=watch n 1 w := by
  change turn (send 1 (memory n w))=_
  rw [signal h]
  exact collected w n 1

theorem payload (h : Over West w) : Over Payload w :=
  fun i t => (show ∀x,West x → Payload x by decide) i (h i t)

theorem result (h : Over West w) (n : Nat) :
    turns (start w n true true) (3*(n+1)+2)=watch (n+1) 1 w := by
  rw [turns.add,activated (payload h)]
  exact readout h _

theorem report (h : Over West w) (n : Nat) :
    let t := tape w n true true
    read t (stamp t (3*(n+1)+2))=watch (n+1) 1 w := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact result h n

theorem other (h : Over West w) (e : w≠[]) (n : Nat) (a b : Bool) (g : (a&&b)=false) :
    ¬drains (start w n a b) := by
  rw [Depth.drop _ (3*(n+1)),activated (payload h)]
  apply live
  · cases a <;> cases b <;> first | contradiction | decide
  · intro i v
    obtain ⟨d,t,k⟩ := List.mem_flatMap.mp v
    rw [tagAt] at k
    rcases List.mem_append.mp k with k|k
    · have z := (List.mem_replicate.mp k).2
      subst i
      exact (show ∀p,Safe p 1 by decide) _
    obtain rfl := List.mem_singleton.mp k
    exact (show ∀p d,West d → Safe p d by decide) _ _ (h _ t)
  intro z
  have y := (advance (payload h) (n+1)).2.2.1
  rw [z] at y
  exact e y.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
