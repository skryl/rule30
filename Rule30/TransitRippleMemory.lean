import Rule30.TransitRippleRail

/-!
Read the unbounded integer from the current controller and raw storage
rays. The decoder does not take elapsed time. Between successive
command launches each raw word is carried to the next by an
invertible unitriangular map independent of the width.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open Arithmetic (Tape Transform Unitriangular)

def high (x : Row) (m : Nat) :=
  let q := observe x
  Post.decode (window q 0) (sample q x) m

def read (x : Row) (m : Nat) := (observe x).value+4*high x m
def push (q : Low) : Transform := Post.convert (window q 0) (window q 128)
def pull (q : Low) : Transform := Post.convert (window q 128) (window q 0)

theorem push.unit (q : Low) : Unitriangular (push q) :=
  Post.convert.unit (window.digital q 0) (window.digital q 128)

theorem push.undo (q : Low) (w : Tape) : pull q (push q w)=w :=
  Post.convert.undo (window.digital q 0) (window.digital q 128) w

namespace State
variable (s : State)

theorem high (m : Nat) : Ripple.high s.encode m=s.y%2^m := by
  rw [Ripple.high,s.ready.observe]
  exact (congrArg (fun w => Post.decode (window s.q 0) w m) (window.zero s.q s.y).symm).trans
    (Post.decode.current (window.digital s.q 0) m s.y)

theorem number_read (m : Nat) : Ripple.read s.encode m=s.number%(4*2^m) := by
  rw [Ripple.read,s.ready.observe,s.high]
  have small : s.q.value≤3 := by
    unfold Low.value
    cases s.q.e <;> cases s.q.h <;> decide
  have lt := Nat.mod_lt s.y (Nat.two_pow_pos m)
  have eq : s.number=s.q.value+4*(s.y%2^m)+4*2^m*(s.y/2^m) := by
    rw [Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,Nat.mod_add_div]
    rfl
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show s.q.value+4*(s.y%2^m)<4*2^m by omega)]

theorem every (k m : Nat) :
    Ripple.read (frame s.encode (128*k)) m=(s.iter k).number%(4*2^m) := by
  rw [s.forever,number_read]

theorem push : Ripple.push s.q (sample s.q s.encode)=sample s.next.q s.next.encode := by
  have h := Post.convert.spec (window.digital s.q 0) (window.digital s.q 128) s.y
  rw [window.zero] at h
  have a : window s.q 128 s.y=sample s.next.q s.next.encode := by
    funext i
    change frame s.encode 128 (s.q.rail.ray i)=s.next.encode (s.q.next.rail.ray i)
    rw [s.advance,Low.same]
  exact h.trans a

theorem recover :
    pull s.q (sample s.next.q s.next.encode)=sample s.q s.encode := by
  rw [← s.push,Ripple.push.undo]

theorem unique (t : State) (h : s.encode=t.encode) : s=t := by
  have e : s.q=t.q := by rw [← s.ready.observe,h,t.ready.observe]
  let m := s.y+t.y
  have eq : s.y=t.y := by
    have big : m<2^m := Nat.lt_two_pow_self
    have r := s.high m
    rw [h,t.high,Nat.mod_eq_of_lt (show t.y<2^m by unfold m at *;omega),
      Nat.mod_eq_of_lt (show s.y<2^m by unfold m at *;omega)] at r
    exact r.symm
  exact (show s=⟨s.q,s.y⟩ from rfl).trans (by rw [e,eq])

end State
end Rule30.Transit.Ripple
