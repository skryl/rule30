import Rule30.BobbinLogicReturnCutProbe

/-! Every Boolean table on two base-five digits. Two high residues
encode each Boolean, allowing the row sum to be balanced. In the raw
binary queue a single fixed position from the end carries the answer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def sum (u : Digit → Digit) := u 0 + u 1 + u 2 + u 3 + u 4

def boost (k q : Digit) : Digit := if q.val<k.val then 2 else 0

def balance (u : Digit → Digit) (q : Digit) :=
  u q + boost (2*sum u) q

theorem total (u : Digit → Digit) : sum (balance u)=0 := by
  have dist : ∀a b c d : Digit,a+b+(c+d)=a+c+(b+d) := by decide
  have join (u v : Digit → Digit) : sum (fun q => u q+v q)=sum u + sum v := by
    rw [sum,sum,sum,dist (u 0) (v 0),dist (u 0+u 1) (v 0+v 1),
      dist (u 0+u 1+u 2) (v 0+v 1+v 2),
      dist (u 0+u 1+u 2+u 3) (v 0+v 1+v 2+v 3)]
  exact (join u (boost (2*sum u))).trans
    ((show ∀s : Digit,s+sum (boost (2*s))=0 by decide) _)

theorem filled (u : Digit → Digit) (q : Digit) :
    complete (balance u) q = balance u q := by
  rw [complete]
  split
  next h =>
    rw [h]
    exact (show ∀x y : Digit,x+y=0 → 0-x=y by decide) _ _ (total u)
  next => rfl

abbrev Flags := Digit → Digit → Bool

def residue (v : Bool) : Digit := if v then 4 else 0

def desired (f : Flags) (a q : Digit) :=
  residue (f a (digit a q)) - tag a q - base a q

def setup (f : Flags) (a : Digit) := balance (desired f a)

def tape (f : Flags) (N : Nat) : Word := binary (setup f) N

theorem target (f : Flags) (a q : Digit) :
    base a q + complete (setup f a) q + tag a q =
      residue (f a (digit a q)) + boost (2*sum (desired f a)) q := by
  rw [setup,filled,balance]
  exact (show ∀x y d b : Digit,x+(d-y-x+b)+y=d+b by decide) _ _ _ _

def signal (v : Bool) (k q : Digit) : Word :=
  birth (residue v + boost k q)

theorem third (v : Bool) (k q : Digit) :
    (signal v k q).reverse[2]?=some v := by decide +revert +kernel

/-- The four-sweep output for *every* unbounded quotient n and all
25 pairs of digits. The program is fixed once the table is chosen. -/
theorem bit (f : Flags) (n : Nat) (a b : Digit) :
    let s := tape f (width n a b)
    (HiddenTile.Ivy.Fifo.line source s (stamp s 4)).reverse[2]?=some (f a b) := by
  dsimp only
  obtain ⟨w,h⟩ := raw n a (second a b) (setup f)
  rw [target,decode] at h
  rw [tape,h,List.reverse_append,List.getElem?_append_left]
  · exact third _ _ _
  · change 2 < (signal (f a b) _ _).reverse.length
    exact (show ∀v k q,2 < (signal v k q).reverse.length by decide) _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
