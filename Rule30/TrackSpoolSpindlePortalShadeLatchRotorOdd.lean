import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBits

/-!
The four odd labels are exactly two positive pins. A six-ray command
flips the first pin when the second is low. The ordinary P command
rotates and complements the pins, so both directions of control are
available on the same format.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 6100
set_option maxHeartbeats 6300000

namespace Shade.Latch.Rotor.Odd
variable {s x : Tape} {a b c : Bool} {n : Nat}

def pair : Bool → Bool → Index
  | false,false => 5
  | true,false => 1
  | false,true => 3
  | true,true => 7

theorem pins (a b : Bool) : word (pair a b)=460+a.toNat+16*b.toNat := by
  cases a <;> cases b <;> rfl

def certified (w d : Nat) (h : Trace) (q r : Index) :=
  let v := word q+512*w
  (∀j : Fin (d+9),
    (if j.val<9 then (word q).testBit j.val else w.testBit (j.val-9))=v.testBit j.val) ∧
  free (d+7) (Range.pack v (d+7)) h=true ∧
  read (band (Range.pack v (d+7)) h.length) d 9 (word r)=true

theorem transfer {q r : Index} {w d : Nat} {h : Trace}
    (ok : certified w d h q r) (l : 2≤n) (e : drop x n=join q (plate w d h s)) :
    drop (steps x h.length) (n+d)=join r s := by
  have p : Window x n (d+7+2) (word q+512*w).testBit := by
    intro j hj
    refine (congrFun e j).trans ?_
    rw [join,Rec.concat,←show (if j<9 then (word q).testBit j else w.testBit (j-9))=
      (word q+512*w).testBit j from ok.1 ⟨j,hj⟩]
    split
    · rfl
    rw [plate,Rec.concat,if_pos (by omega)]
  apply together
  · exact see (v:=[]) (t:=h.length) l p rfl (by rw [survey];exact ok.2.2) (by omega)
  have f : Future x (n+d+9) h := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm 2 n] at p ⊢
    rw [show n+2+d+9=n+2+(d+7+2) by omega]
    exact free_ok (Range.inside p) ok.2.1
  have t : trace (steps x h.length) (n+d+9) h.length=h.reverse := f
  rw [Repeat.before,t,show n+d+9=n+9+d by omega,Rec.split x,Rec.split x,
    e,join,Rec.tail,plate,Rec.tail,Repeat.packed]

def flip (s : Tape) := plate 46 6 (digits "2120") s

theorem check (a b : Bool) :
    certified 46 6 (digits "2120") (pair a b) (pair (a ^^ !b) b) := by
  unfold certified
  cases a <;> cases b <;> decide +kernel

theorem toggle (l : 2≤n) (e : drop x n=join (pair a b) (flip s)) :
    drop (steps x 4) (n+6)=join (pair (a ^^ !b) b) s :=
  transfer (check a b) l e

theorem rotate (l : 2≤n) (e : drop x n=join (pair a b) (Op.perm.load s)) :
    drop (steps x 41) (n+60)=join (pair b (!a)) s := by
  have h := Op.go (c:=.perm) l e
  rw [show Op.perm.apply (pair a b)=pair b (!a) by cases a <;> cases b <;> rfl] at h
  exact h

end Shade.Latch.Rotor.Odd
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
