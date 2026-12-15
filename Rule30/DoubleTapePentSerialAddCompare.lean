import Rule30.DoubleTapePentSerialAddReturn

/-!
The first sum is X+1. The second adds the complemented digits of Y,
so the final carry decides X≥Y. Each projection of the supplied tape
is a function of just one operand and the chosen width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
open Two.Feedback
open Five.Add.Word (X Y xBits yBits)
set_option Elab.async false

def columns : Nat → Nat → Nat → Word
  | 0,_,_ => []
  | n+1,x,y => ⟨decide (x%2=1),decide (y%2=0)⟩::columns n (x/2) (y/2)

def bits (x y : Nat) := (max (x+1) y).log2+1

theorem fits (x y : Nat) : x+1<2^bits x y ∧ y<2^bits x y := by
  have h : max (x+1) y<2^bits x y := Nat.lt_log2_self
  omega

theorem size (n x y : Nat) : (columns n x y).length=n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [columns,List.length_cons,ih]

theorem independent (n x y p r : Nat) :
    xBits (columns n x y)=xBits (columns n x r) ∧
    yBits (columns n x y)=yBits (columns n p y) := by
  induction n generalizing x y p r with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (x/2) (y/2) (p/2) (r/2)
    unfold xBits yBits at *
    simp only [columns,List.map_cons,a,b,and_self]

theorem values (n x y : Nat) (hx : x<2^n) (hy : y<2^n) :
    X (columns n x y)=x ∧ Y (columns n x y)+y+1=2^n := by
  induction n generalizing x y with
  | zero =>
    change 0=x ∧ 0+y+1=1
    simp only [Nat.pow_zero] at hx hy
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy ⊢
    obtain ⟨a,b⟩ := ih (x/2) (y/2) (by omega) (by omega)
    unfold X Y xBits yBits at *
    simp only [columns,List.map_cons,Five.PairLatch.value,a]
    have c : (decide (x%2=1)).toNat=x%2 := by
      by_cases e : x%2=1
      · simp [e]
      simp [e];omega
    have d : (decide (y%2=0)).toNat+y%2=1 := by
      by_cases e : y%2=0
      · simp [e]
      simp [e];omega
    omega

theorem compare (n x y : Nat) (hx : x+1<2^n) (hy : y<2^n) :
    let w := columns n x y
    Five.PairLatch.value (raised w 1)=x+1 ∧
    (right (last w 1)=true ↔ y≤x) ∧
    Five.PairLatch.value (added w 1)+y=if y≤x then x else x+2^n := by
  dsimp only
  obtain ⟨a,b⟩ := values n x y (by omega) hy
  have c := (low (columns n x y) 1).1
  rw [a,show (left 1).toNat=1 by rfl,size,Nat.mod_eq_of_lt hx] at c
  have d := (overflow (columns n x y) 1).2
  have e := (balance (columns n x y) 1).2
  rw [size,c,show (right 1).toNat=0 by rfl] at d e
  refine ⟨c,by rw [d];omega,?_⟩
  cases f : right (last (columns n x y) 1) <;> simp [f] at d e <;> split <;> omega

theorem phase (n x y : Nat) (hx : x+1<2^n) (hy : y<2^n) :
    exit (last (columns n x y) 1)=if y≤x then 0 else 3 := by
  have d := (compare n x y hx hy).2.1
  have e := (overflow (columns n x y) 1).1
  rw [size,(values n x y (by omega) hy).1,show (left 1).toNat=1 by rfl] at e
  have c : ∀ q : Register, left q=false → exit q=if right q then 0 else 3 :=
    by decide +kernel
  rw [c _ (by cases a : left (last (columns n x y) 1) <;> simp [a] at e ⊢;omega)]
  simp only [d]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
