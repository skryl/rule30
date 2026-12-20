import Rule30.BobbinLogicReturnProcessor

/-! A compact timer that works under any word of earlier data packets.
It preserves every earlier packet and releases an arbitrary literal
continuation. Its guards are themselves installed using shorter timers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Action (rep)
open Drift (Sends)
open Frame
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def left : Tape := [1,0,0,2,0,0,0,1,1,1,1]
def right := rep left 4

def token : Digit → Tape
  | ⟨0,_⟩ => [2]
  | ⟨1,_⟩ => [0,0,2,0,0,0]
  | ⟨2,_⟩ => [0,2,0,0,0,0]
  | ⟨3,_⟩ => [0,0,0,2,0,0,0,2,0,0,2,2,2,2,0,0]
  | _     => [0,0,0,2,2,0,0,0,2,0,0,2,2,2,0,0]

def encode (u : Tape) := u.flatMap token

theorem open_guard (b : Bool) : Emits [wait b] left [.fire b] [] := by
  apply once _ (Nat.zero_le _)
  apply Reel.sound
  cases b <;> decide +kernel

theorem close_guard (b : Bool) : Emits [.fire b] right [wait b] [] := by
  apply once _ (Nat.zero_le _)
  apply Reel.sound
  cases b <;> decide +kernel

theorem preserve (b : Bool) (d : Digit) :
    Emits [wait b] (token d) [wait b] (token d) := by
  apply once _ (Nat.le_refl _)
  apply Reel.sound
  cases b <;> decide +revert +kernel

theorem expose (b : Bool) (d : Digit) :
    Emits [.fire b] (token d) [.fire b] [d] := by
  apply once
  · apply Reel.sound
    cases b <;> decide +revert +kernel
  decide +revert

theorem protect (b : Bool) (u : Tape) :
    Emits [wait b] (encode u) [wait b] (encode u) := by
  induction u with
  | nil => exact idle _
  | cons d u ih =>
    rw [encode,List.flatMap_cons]
    exact (preserve b d).join ih

theorem unpack (b : Bool) (u : Tape) : Emits [.fire b] (encode u) [.fire b] u := by
  induction u with
  | nil => exact idle _
  | cons d u ih =>
    rw [encode,List.flatMap_cons]
    exact (expose b d).join ih

theorem protect_all (xs : List Bool) (u : Tape) :
    Emits (request xs) (encode u) (request xs) (encode u) := by
  induction xs with
  | nil => exact .nil _
  | cons b xs ih => exact (protect b u).serial ih

theorem frame {xs : List Bool} {l r : Tape} (b : Bool) (u : Tape)
    (p : Emits (request xs) l (request xs) left)
    (q : Emits (request xs) r (request xs) right) :
    Emits (request (xs++[b])) (l++encode u++r) (request (xs++[b])) u := by
  rw [request_add]
  have a := p.serial (open_guard b)
  have c := (protect_all xs u).serial (unpack b u)
  have e := q.serial (close_guard b)
  have f := (a.join c).join e
  rw [List.nil_append,List.append_nil] at f
  exact f

def delay : Nat → Tape → Tape
  | 0,u => u
  | n+1,u => delay (n/2) left ++ encode (delay (n-n/2) u) ++ delay (n/2) right
termination_by n _ => n
decreasing_by all_goals omega

theorem delayed (n : Nat) (u : Tape) (xs : List Bool) (l : xs.length=n) :
    Emits (request xs) (delay n u) (request xs) u := by
  induction n using Nat.strongRecOn generalizing xs u with
  | ind n ih =>
    cases n with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero l,delay]
      exact .nil _
    | succ n =>
      let ys := xs.take (n/2)
      have f : ys.length=n/2 := by unfold ys;rw [List.length_take];omega
      have g : (xs.drop (n/2)).length=n+1-n/2 := by rw [List.length_drop,l]
      have h : ys++xs.drop (n/2)=xs := List.take_append_drop ..
      cases e : xs.drop (n/2) with
      | nil => rw [e,List.length_nil] at g; omega
      | cons b zs =>
        rw [e,List.length_cons] at g
        rw [e,show ys++b::zs=ys++[b]++zs by rw [List.append_assoc];rfl] at h
        rw [←h,request_add,delay]
        exact (frame b _ (ih (n/2) (by omega) _ ys f) (ih (n/2) (by omega) _ ys f)).serial
          (ih (n-n/2) (by omega) u zs (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
