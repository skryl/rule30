import Rule30.Quad.RisingRelay

/-!
The shifted detector and the shifted second site use only the given
row and Rule 30 updates. A separate one-site comparison at the first
location reverses both. No change at the second site is necessary.
-/
namespace Rule30.Quad.Rising
open Parity.Choice.Link (Chain)
open Compact (alarm)
open Fresh (assign)

variable {x : Row} {m q k d r : Nat} {b : Bool}

theorem second_eq (h : Bounded x r) (deep : r+512<m) (q k : Nat) :
    second x m q k (x 8)=run x (target m q+k) := by
  rw [second,ordinary h deep,first,←run_add,target,Nat.add_assoc]

def IsTest (x : Row) (m q k d : Nat) (b : Bool) :=
  let D := delay m
  let E := target m q
  let u := run x D
  let y := assign u (↑D+8) (!u (↑D+8))
  let v := run y (delay m*q+k)
  u (↑D+8)=x 8 ∧
  (∀ j, y j≠u j ↔ j=↑D+8) ∧
  run x (E+k) (↑E+8)=false ∧ v (↑E+8)=true ∧
  run x (E+k+d) (↑E+1)=b ∧ run v d (↑E+1)=(!b) ∧
  (alarm.fires (shift (run x (E+k+d)) E) ↔ b=true) ∧
  (alarm.fires (shift (run v d) E) ↔ b=false) ∧
  (alarm.fires (shift (run (assign v (↑E+8) false) d) E) ↔ b=true)

theorem direct (w : Chain x k d b) (h : Bounded x r) (bound : 8≤r)
    (deep : r+512<m) (short : k+d≤13) (q : Nat) : IsTest x m q k d b := by
  have a := arrive w h bound deep short q (x 8)
  have c := arrive w h bound deep short q (!(x 8))
  have z := restore w h bound deep short q (!(x 8)) false
  have e : first x m (↑(delay m)+8)=x 8 := before h deep
  have flip : (x 8 ^^ !x 8)=true := by cases x 8 <;> rfl
  simp only [Bool.xor_self,Bool.xor_false,second_eq h deep,←run_add] at a
  simp only [flip,Bool.xor_true,Bool.not_eq_true] at c
  simp only [Bool.xor_false] at z
  unfold IsTest
  dsimp only
  have s : run x (delay m) (↑(delay m)+8)=x 8 := e
  rw [s]
  refine ⟨rfl,?_,a.1,c.1,a.2.1,c.2.1,a.2.2,by simpa [second,setFirst,first] using c.2.2,z.2⟩
  intro j
  by_cases p : j=↑(delay m)+8 <;> simp [assign,p,s]

theorem spacing (m q : Nat) : target m q=delay m+delay m*q := rfl

end Rule30.Quad.Rising
