import Rule30.PentaTollEyeInput
import Rule30.PentaTollEyeBusy

/-! An alternative target for physical return. Erase the lows
from each raw channel and keep the fixed labels of the highs.
One direction of prefix matching will suffice. There are no
delivery deadlines, buffer size bounds or chronological provisos. -/
namespace Rule30.Penta.Toll.Eye
open Pitch (slide strip)
set_option Elab.async false
variable {α Q : Type}

def names (a : Nat → α) (w : Nat → Bool) (j : Nat) :=
  if w j then some (a j) else none

def record (a : Nat → α) (w : Nat → Bool) (j n : Nat) := strip (slide (names a w) j n)

theorem merge (a : Nat → α) (w : Nat → Bool) (j n m : Nat) :
    record a w j (n+m)=record a w j n++record a w (j+n) m := by
  rw [record,Pitch.join,Pitch.stripSum];rfl

theorem grow (a : Nat → α) (w : Nat → Bool) {j n : Nat} (e : j≤n) :
    (record a w 0 j).length≤(record a w 0 n).length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [merge,List.length_append]
  omega

variable (u : Station.Driver Q)
def inlet (x : Row) := names u.label (u.contacts x)
def outlet (x : Row) := names u.label (lamp x)
def received (x : Row) := record u.label (u.contacts x)
def sentOut (x : Row) := record u.label (lamp x)
def phase (x : Row) := u.acc (u.contacts x)
def Matched (x : Row) (k j : Nat) :=
  received u x 0 j=Triad.beginAt u.s++sentOut u x 0 k

def Ordered (x : Row) := ∀k,∃j,Matched u x k j

theorem strict {x : Row} {j k t : Nat} {w : Triad.Word Q}
    (h : received u x 0 t=received u x 0 j ++ w) (e : w≠[]) (a : k≤j) : k<t := by
  apply Decidable.byContradiction
  intro g
  have b : (received u x 0 t).length≤(received u x 0 j).length :=
    grow u.label (u.contacts x) (j:=t) (n:=j) (by omega)
  rw [h,List.length_append] at b
  have := List.length_pos_iff.mpr e
  omega

theorem nextMatch {x : Row} {j n t : Nat} {w : Triad.Word Q}
    (b : Matched u x (u.D*j) (j+n))
    (a : Matched u x (u.D*(j+n)) t)
    (h : sentOut u x (u.D*j) (u.D*n)=w) (e : w≠[]) :
    ∃m,0<m ∧ t=j+n+m ∧ received u x (j+n) m=w := by
  unfold Matched at a b
  rw [Nat.mul_add,sentOut,merge,Nat.zero_add,←sentOut,h,←List.append_assoc,←b] at a
  have l := strict u a e (Nat.le_refl _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rw [received,merge,Nat.zero_add] at a
  exact ⟨m,by omega,rfl,List.append_cancel_left a⟩

end Rule30.Penta.Toll.Eye
