import Rule30.ForwardLoomAgeSum

/-! A single changed frame in a constant background. -/
namespace Rule30.ForwardLoom.Weights
open SparseTag (Bits)
open SparseTag.Duel (copies)
open Rotor.Front.Pair.Compass.Queue

def band (u v x : Bits) (m n : Nat) := copies u m++(v++(copies u n++x))

theorem baseBand (u x : Bits) (m n : Nat) :
    band u u x m n=copies u (m+1+n)++x := by
  induction m with
  | zero =>
    rw [band,copies,List.nil_append,Nat.zero_add,Nat.add_comm,Nat.add_one,copies,
      List.append_assoc]
  | succ m ih =>
    rw [band,copies,List.append_assoc,←band,ih,
      show m.succ+1+n=(m+1+n)+1 by omega,copies,List.append_assoc]

theorem spread {u v : Bits} (x : Bits) (m n r s : Nat) (len : v.length=u.length)
    (gap : body v+r=body u+s) :
    body (band u v x m n)+2^(3*u.length*m)*r=
      body (band u u x m n)+2^(3*u.length*m)*s := by
  have a (w : Bits) : body (v++w)+r=body (u++w)+s := by
    rw [append,append,len]
    omega
  rw [band,band,append (copies u m),append (copies u m),sizeCopies,
      ←Nat.mul_assoc,Nat.add_assoc,Nat.add_assoc,←Nat.mul_add,←Nat.mul_add,a]

theorem measured {u v : Bits} (x : Bits) (m n r s : Nat) (l : 0<u.length)
    (len : v.length=u.length) (gap : body v+r=body u+s) :
    body (band u v x m n)+2^(3*u.length*m)*r=
      series (3*u.length) (body u) (m+1+n)+2^(3*u.length*(m+1+n))*body x+
        2^(3*u.length*m)*s := by
  rw [spread _ _ _ _ _ len gap,baseBand,append,packed _ l,sizeCopies,←Nat.mul_assoc]

end Rule30.ForwardLoom.Weights
