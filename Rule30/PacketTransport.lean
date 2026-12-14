import Rule30.PacketProfile

/-!
An arbitrary unread tail has a canonical transport independent of
the computation. A final one-key change applies the register. On the
cylinder whose transported head is three, only that head is affected.
-/
namespace Rule30.Diagonal.Packets
open Sections
open Forward (Op act)
open GrowingWord (three two)

def schedule (y : Bool) : Nat → List Key
  | 0 => []
  | i+1 => profile y (228+i) :: schedule y i

def transport := applyKeys (schedule true 84)

def lower (u : Tape) := enc .complement (undo u)

def updateTail (y : Bool) (u : Tape) := if y then u else lower u

variable {u : Tape} {n : Nat} {x : Bool} {c : Op}

theorem Window.keys (h : Window u n x c) (k : Nat) (hi : k≤84) :
    Sections.keys u (n+227) k = schedule (act c x) k := by
  obtain ⟨v,a,e⟩ := h.complete
  rw [e.carries (n+227) (by omega)]
  clear e
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Sections.keys,ih (by omega),a.profile _ (by omega),schedule]

theorem common (y : Bool) {k : Nat} (le : k≤83) :
    schedule y k = schedule true k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [schedule,schedule,ih (by omega),profile,profile,if_neg (by omega),if_neg (by omega)]

theorem act_schedule (y : Bool) (v : Tape) :
    applyKeys (schedule y 84) v = updateTail y (transport v) := by
  cases y with
  | true => rfl
  | false =>
    rw [show 84=83+1 by decide,schedule,common false (by decide),applyKeys]
    have e (a : Tape) : enc .reflect a = turn a := (GrowingWord.start a).symm
    have f : transport v = turn (applyKeys (schedule true 83) v) :=
      e _
    rw [updateTail,if_neg (by decide),lower,f,(inverse _).1]
    rfl

theorem Window.transport (h : Window u n x c) :
    drop (powers u 84) (n+228) =
      updateTail (act c x) (Packets.transport (drop u (n+228))) := by
  rw [show n+228=n+227+1 by omega,sectionAt,h.keys _ (by decide),act_schedule]

theorem lower_three (h : u 0 = three) (i : Nat) :
    lower u i = if i=0 then two else u i := by
  induction i with
  | zero => rw [lower,enc,undo,h];rfl
  | succ i ih =>
    rw [lower,enc,undo,if_neg (by omega)]
    change send _ (lower u i) = _
    rw [ih]
    by_cases z : i=0
    · rw [if_pos z,z,h]
      have e (d : Digit) : send (takeBack d three) two = d := by
        rcases d with ⟨a,b⟩
        cases a <;> cases b <;> rfl
      exact e _
    rw [if_neg z]
    simp [takeBack,send,localRule,Bool.xor_assoc]

theorem stationary (w : Stream) : transport (stream w) = stream w := by
  let v : Stream := fun i => if i=0 then 3 else w (i-1)
  have h := start true v
  have s : (fun i => v (i+1)) = w := by
    funext i
    simp [v]
  have a : act (v 0) true = true := by change act 3 true = true;decide
  have out := h.next.data
  rw [s,a] at out
  have e : marked true w = stream w := by
    funext i
    cases i with
    | zero => exact (commands (w 0)).1.symm
    | succ i => exact if_neg (by omega)
  have f : drop (input true v) (2+228) = stream w := by
    funext i
    have t := congrFun h.data (228+i)
    rw [drop,marked,if_neg (by omega),concat] at t
    have r := GrowingWord.beyond (command (v 0)) (stream (fun j => v (j+1))) i
    rw [length,s] at r
    rw [drop,Nat.add_assoc,t,s,r]
  rw [e,h.window.transport,f,a] at out
  exact out

end Rule30.Diagonal.Packets
