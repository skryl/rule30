import Rule30.SwitchSeal

/-!
Invert a finite number of Rule 30 ticks on a half-row, from right
to left. The input consists solely of the next unread tape and a
block header. This construction never evaluates the controller.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet

def solve (r : Row) (i : Int) (t : Nat) (z : Bool) :=
  Forward.put r i (z ^^ (right r t i ^^ r i))

theorem solved (r : Row) (i : Int) (t : Nat) (z : Bool) :
    right (solve r i t z) t i = z := by
  rw [solve,Mini.Contact.difference]
  cases right r t i <;> cases r i <;> cases z <;> rfl

def grow (q : Row) (w t u : Nat) : Nat → Row
  | 0 => fun i => if i<0 then u.testBit (i+w).toNat else false
  | n+1 => solve (grow q w t u n) (-↑w-↑n-1) t (q (-↑n-1))

/-- u occupies the last w sites before the input ray 0. At every
lower site i the desired image is q(i+w). -/
def build (q : Row) (w t u : Nat) : Row :=
  fun i => grow q w t u (-↑w-i).toNat i

variable {r q : Row} {w t u n m : Nat}

theorem settled (q : Row) (w t u : Nat) (le : n≤m) (i : Int) (hi : -↑w-↑n≤i) :
    grow q w t u m i = grow q w t u n i := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    rw [grow,solve,Forward.put,if_neg (by omega)]
    exact ih (by omega)

theorem by_depth (q : Row) (w t u n : Nat) (i : Int) (hi : -↑w-↑n≤i) :
    build q w t u i = grow q w t u n i := by
  exact (settled q w t u (n:=(-↑w-i).toNat) (m:=n) (by omega) i (by omega)).symm

theorem built (q : Row) (w t u : Nat) : Has (build q w t u) (0-↑w) w u := by
  intro i hi
  rw [by_depth _ _ _ _ 0 _ (by omega),grow]
  simp only [if_pos (by omega : (0:Int)-w+i<0),
      show (0-↑w+↑i+↑w:Int).toNat=i by omega]

theorem build_blank (q : Row) (w t u : Nat) (i : Int) (hi : 0≤i) :
    build q w t u i = false := by
  rw [by_depth _ _ _ _ 0 _ (by omega),grow]
  simp only [if_neg (by omega : ¬i<0)]

theorem image (q : Row) (w t u : Nat) :
    Same (right (build q w t u) t) (0-↑w) q 0 := by
  intro i hi
  let n := (-i-1).toNat
  have a := solved (grow q w t u n) (-↑w-↑n-1) t (q (-↑n-1))
  rw [show 0-(w:Int)+i= -↑w-↑n-1 by unfold n;omega,
      show (0:Int)+i= -↑n-1 by unfold n;omega]
  apply Eq.trans _ a
  apply Spatial.cone
  intro l hl
  rw [by_depth _ _ _ _ (n+1) _ (by omega),grow]

theorem transmit {p : Int} (h : Same r p (build q w t u) 0)
    (fit : 2*t=w+4) (ok : Sealed w t u) :
    Same (right r t) (p-w) q 0 := by
  intro i hi
  exact (h.forward fit ok (built _ _ _ _) _ hi).trans (image _ _ _ _ _ hi)

def stitch (p : Card) (q : Row) :=
  build (build q 6 5 (reader p.e)) 18 11 (writer p)

end Rule30.Switch
