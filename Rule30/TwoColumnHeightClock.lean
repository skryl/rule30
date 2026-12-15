import Rule30.TwoColumnHeightLimit

/-!
A linear first-halt bound when Y never increases. A whole Y layer
can allow X to grow by at most M. The charge 2M+1 per Y keeps
different layers disjoint even at their endpoints.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State)
variable {m : Nat} {p : Table m} {s : State m} {h i j : Nat}

def downhill (p : Table m) (s : State m) (h : Nat) :=
  ∀ i j, i≤j → j≤h → (stateAt p s j).y≤(stateAt p s i).y

theorem gain (a : First.atStep p s h) (u : downhill p s h) (e : i≤j) (l : j≤h) :
    (stateAt p s j).x≤(stateAt p s i).x+(m+1)*((stateAt p s i).y-(stateAt p s j).y+1) := by
  have r := limit (drop a (i:=i) (by omega)) (t:=j-i) (by omega)
    (stateAt p s i).x (stateAt p s j).y ((stateAt p s i).y-(stateAt p s j).y+1)
    (Nat.le_refl _) (by
      intro k v _
      rw [← add]
      have := u i (i+k) (by omega) (by omega)
      exact ⟨u _ _ (by omega) l,by omega⟩)
  rw [← add,Nat.add_sub_of_le e] at r
  exact r

def credit (s : State m) := s.x+(2*(m+1)+1)*s.y

theorem layers (a : First.atStep p s h) (u : downhill p s h) (e : i≤j) (l : j≤h)
    (v : (stateAt p s j).y<(stateAt p s i).y) :
    credit (stateAt p s j)<credit (stateAt p s i) := by
  have k := gain a u e l
  let x := (stateAt p s i).y
  let y := (stateAt p s j).y
  have z : x-y+1+2*y≤2*x := by unfold x y;omega
  have f := Nat.mul_le_mul_left (m+1) z
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 2 x] at f
  unfold x y at f
  unfold credit
  rw [Nat.add_mul,Nat.add_mul (2*(m+1)) 1, Nat.one_mul,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem unique (a : First.atStep p s h) (u : downhill p s h) (e : i<j) (l : j≤h) :
    ((stateAt p s i).pc,credit (stateAt p s i))≠
      ((stateAt p s j).pc,credit (stateAt p s j)) := by
  intro w
  obtain ⟨g,f⟩ := Prod.mk.inj w
  have y : (stateAt p s i).y=(stateAt p s j).y := by
    have v := u i j (by omega) l
    by_cases k : (stateAt p s j).y<(stateAt p s i).y
    · have := layers a u (Nat.le_of_lt e) l k;omega
    omega
  have x : (stateAt p s i).x=(stateAt p s j).x := by
    rw [credit,credit,y] at f
    exact Nat.add_right_cancel f
  apply distinct a e l
  calc
    _ = Config.mk (stateAt p s i).pc (stateAt p s i).x (stateAt p s i).y := rfl
    _ = _ := by rw [g,x,y]

theorem capped (a : First.atStep p s h) (u : downhill p s h) (l : i≤h) :
    credit (stateAt p s i)≤credit s+(m+1) := by
  have k := u 0 i (by omega) l
  by_cases e : (stateAt p s i).y<(stateAt p s 0).y
  · have t : credit (stateAt p s i)<credit s := layers a u (Nat.zero_le _) l e
    omega
  have y : (stateAt p s i).y=s.y := (show _=(stateAt p s 0).y by omega)
  have g := gain a u (Nat.zero_le _) l
  change (stateAt p s i).x≤s.x+(m+1)*(s.y-(stateAt p s i).y+1) at g
  rw [y,Nat.sub_self,Nat.zero_add,Nat.mul_one] at g
  rw [credit,credit,y]
  omega

theorem clock (a : First.atStep p s h) (u : downhill p s h) :
    h<(m+1)*(credit s+(m+1)+1) := by
  rw [← volume]
  exact size _ (fun i => ((stateAt p s i).pc,credit (stateAt p s i))) (h+1)
    (fun i v => contains _ (Nat.lt_succ_of_le (capped a u (by omega))))
    (fun i j e l => unique a u e (by omega))

end Rule30.Two.Column.Path.Height
