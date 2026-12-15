import Rule30.DoubleTapePentFront
import Rule30.TwoFiveAddWord

/-!
Two serial sums. The first adds a carry to X. The second consumes
the low bits of that first sum and adds Y and its own carry. At most
one carry can be active after a completed column.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
open Two.Feedback
open Five.Add (Column)
open Five.Add.Word (X Y xBits yBits)
set_option Elab.async false

abbrev Register := Fin 3
abbrev Word := List Column

def left (q : Register) := decide (q=1)
def right (q : Register) := decide (q=2)
def packet (q : Register) : State := [1,4,2][q.val]!
def half (u : Column) (q : Register) := u.x ^^ left q
def lower (u : Column) (q : Register) : Column := ⟨half u q,u.y⟩
def total (u : Column) (q : Register) := (lower u q).total (right q)
def next (u : Column) (q : Register) : Register :=
  if u.x && left q then 1 else if (lower u q).carry (right q) then 2 else 0

def last : Word → Register → Register
  | [],q => q
  | u::w,q => last w (next u q)

def raised : Word → Register → List Bool
  | [],_ => []
  | u::w,q => half u q::raised w (next u q)

def added : Word → Register → List Bool
  | [],_ => []
  | u::w,q => total u q::added w (next u q)

theorem nopair (q : Register) : (left q && right q)=false :=
  by decide +revert +kernel

theorem step (u : Column) (q : Register) :
    left (next u q)=(u.x && left q) ∧
    right (next u q)=(lower u q).carry (right q) ∧
    (half u q).toNat+2*(left (next u q)).toNat=u.x.toNat+(left q).toNat ∧
    (total u q).toNat+2*(right (next u q)).toNat=
      (half u q).toNat+u.y.toNat+(right q).toNat := by
  rcases u with ⟨a,b⟩
  decide +revert +kernel

theorem length (w : Word) (q : Register) :
    (raised w q).length=w.length ∧ (added w q).length=w.length := by
  induction w generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons u w ih =>
    rw [raised,added,List.length_cons,List.length_cons,List.length_cons,
      (ih (next u q)).1,(ih (next u q)).2]
    exact ⟨rfl,rfl⟩

theorem balance (w : Word) (q : Register) :
    Five.PairLatch.value (raised w q)+2^w.length*(left (last w q)).toNat=X w+(left q).toNat ∧
    Five.PairLatch.value (added w q)+2^w.length*(right (last w q)).toNat=
      Five.PairLatch.value (raised w q)+Y w+(right q).toNat := by
  induction w generalizing q with
  | nil => simp [raised,added,Five.PairLatch.value,X,Y,xBits,yBits,last]
  | cons u w ih =>
    obtain ⟨_,_,a,b⟩ := step u q
    have c := ih (next u q)
    unfold X Y xBits yBits at c ⊢
    simp only [raised,added,Five.PairLatch.value,last,List.map_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_right_comm (2^w.length) 2 (left _).toNat,
      Nat.mul_right_comm (2^w.length) 2 (right _).toNat]
    omega

theorem low (w : Word) (q : Register) :
    Five.PairLatch.value (raised w q)=(X w+(left q).toNat)%2^w.length ∧
    Five.PairLatch.value (added w q)=(Five.PairLatch.value (raised w q)+Y w+(right q).toNat)%2^w.length := by
  obtain ⟨a,b⟩ := balance w q
  have h := Five.PairLatch.bound (raised w q)
  have k := Five.PairLatch.bound (added w q)
  rw [(length w q).1] at h
  rw [(length w q).2] at k
  exact ⟨by rw [←a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h],
    by rw [←b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k]⟩

theorem overflow (w : Word) (q : Register) :
    (left (last w q)=true ↔ 2^w.length≤X w+(left q).toNat) ∧
    (right (last w q)=true ↔ 2^w.length≤Five.PairLatch.value (raised w q)+Y w+(right q).toNat) := by
  obtain ⟨a,b⟩ := balance w q
  have h := Five.PairLatch.bound (raised w q)
  have k := Five.PairLatch.bound (added w q)
  rw [(length w q).1] at h
  rw [(length w q).2] at k
  exact ⟨by cases e : left (last w q) <;> simp [e] at a ⊢ <;> omega,
    by cases e : right (last w q) <;> simp [e] at b ⊢ <;> omega⟩

theorem last_append (u v : Word) (q : Register) : last (u++v) q=last v (last u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,last,last,ih]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
