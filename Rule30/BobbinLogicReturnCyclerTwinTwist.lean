import Rule30.BobbinLogicReturnCyclerTwinHalt
import Rule30.BobbinLogicReturnNormal

/-!
A two-point interpolation theorem after one ordinary sweep. The
repeated word may have a nonzero phase shift. The suffix rotates
once for each copy, and the two sides may disagree about its cut.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Twist
open Action (rep)
open Normal (move)
open Branch (sec)
set_option Elab.async false

variable {a b u v : Tape} {f g : Nat → Tape} {i : Digit}

theorem pass (h : ∀n, f (n+1)=u++move i (f n))
    (k : ∀n, g (n+1)=v++move i (g n))
    (e : f 0=a++g 0) (d : f 1=a++g 1) (n : Nat) : f n=a++g n := by
  have z : u++move i a=a++v := by
    rw [h 0,k 0,e,move,List.map_append,←List.append_assoc,←List.append_assoc] at d
    exact List.append_cancel_right d
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [h,k,ih,move,List.map_append,←List.append_assoc,←move,z,List.append_assoc]
    rfl

theorem extend (h : ∀n, f (n+1)=u++move i (f n))
    (k : ∀n, g (n+1)=v++move i (g n))
    (e : a++f 0=b++g 0) (d : a++f 1=b++g 1) (n : Nat) : a++f n=b++g n := by
  rcases List.append_eq_append_iff.mp e with ⟨x,y,z⟩|⟨x,y,z⟩
  · rw [y,List.append_assoc] at d ⊢
    rw [pass h k z (List.append_cancel_left d) n]
  · rw [y,List.append_assoc] at d ⊢
    rw [pass k h z (List.append_cancel_left d.symm) n]

def suffix (w v : Tape) (p : Digit) (n : Nat) :=
  (send p (rep w n ++ v)).ones

theorem follow (w v : Tape) (p : Digit) (n : Nat) :
    suffix w v p (n+1)=sec w p++move (Branch.jump w) (suffix w v p n) := by
  rw [suffix,rep,List.append_assoc,send.append,Affine.endAt]
  change sec w p++sec (rep w n++v) (p+Branch.jump w)=_
  rw [show ∀j k : Digit,j+k=k+j from by decide,Normal.add]
  rfl

def Equal (a w b c d : Tape) (n : Nat) :=
  send 0 (a++rep w n++b)=send 0 (c++rep w n++d)

theorem phases (a w b : Tape) (n : Nat) :
    (send 0 (a++rep w n++b)).write=
      (send 0 (a++rep w 0++b)).write+(Branch.jump (rep w n)) := by
  rw [Affine.endAt,Affine.endAt,rep,List.append_nil,Affine.join,Affine.join,Affine.join]
  exact (show ∀p q r : Digit,0+(p+q+r)=(0+(p+r))+q by decide) _ _ _

theorem items (a w b : Tape) (n : Nat) :
    (send 0 (a++rep w n++b)).ones=
      sec a 0 ++ suffix w b (send 0 a).write n := by
  rw [List.append_assoc,send.append]
  rfl

theorem all {a w b c d : Tape} (e : Equal a w b c d 0)
    (z : Equal a w b c d 1) (n : Nat) : Equal a w b c d n := by
  have h := congrArg State.ones e
  have j := congrArg State.ones z
  rw [items,items] at h j
  apply (show ∀x y : State,x.write=y.write → x.ones=y.ones → x=y from
    by rintro ⟨_,_⟩ ⟨_,_⟩ p q; simp_all)
  · rw [phases a w b n,phases c w d n,e]
  · rw [items,items]
    exact extend (follow w b _) (follow w d _) h j n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Twist
