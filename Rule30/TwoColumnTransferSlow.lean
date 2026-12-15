import Rule30.TwoColumnTransferDebt

/-!
If one direction requires two tests, the two weighted estimates
contract on a round trip. The number of visits to either axis
is unrestricted.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

theorem reset (a : Rate p q k) (c : Rate (swapped p) r j) (u : First.atStep p s h)
    (v : n≤h) :
    cost k (stateAt p s n)≤cost k s+10 ∨
    ∃ i, i<n ∧ (stateAt p s i).x=0 ∧ cost k (stateAt p s n)≤(stateAt p s i).y+12 := by
  obtain ⟨d,e,l,f⟩ := Blind.split (swapped p) (exchange s) n
  simp only [Route.swapped_run] at l f
  simp only [exchange] at l f
  have w := positive a c (Height.drop u (i:=d) (by omega)) (n:=n-d) (by omega)
    (fun t g => by rw [← Height.add];exact f _ (by omega) (by omega))
  rw [← Height.add,Nat.add_sub_of_le e] at w
  rcases l with rfl|⟨i,rfl,z⟩
  · exact Or.inl w
  refine Or.inr ⟨i,e,z,?_⟩
  have t : cost k (stateAt p s (i+1))≤(stateAt p s i).y+2 := by
    rw [Height.last]
    generalize stateAt p s i=d at z ⊢
    rcases a.values with rfl|rfl <;> cases g : p d.pc <;>
      simp [cost,step,z,g] <;> (try split <;> simp) <;> omega
  omega

theorem slow (a : Rate p q 2) (c : Rate (swapped p) r j) (u : First.atStep p s h)
    (e : covers s b) (v : n≤h) :
    2*(stateAt p s n).x≤3*b+48 ∧ (stateAt p s n).y≤3*b+36 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨x,y⟩ := e
    constructor
    · rcases reset a c u v with g|⟨i,f,_,g⟩
      · unfold cost at g;omega
      have := (ih i f (by omega)).2
      unfold cost at g
      omega
    have a' : Rate (swapped (swapped p)) q 2 := by rw [involution];exact a
    have r := reset c a' (Height.mirror u) v
    simp only [cost,Route.swapped_run] at r
    simp only [exchange] at r
    rcases r with g|⟨i,f,_,g⟩
    · rcases c.values with rfl|rfl <;> omega
    have := (ih i f (by omega)).1
    rcases c.values with rfl|rfl <;> omega

theorem contract (a : Rate p q k) (c : Rate (swapped p) r j) (u : First.atStep p s h)
    (e : covers s b) (v : n≤h) (g : k=2 ∨ j=2) :
    min (stateAt p s n).x (stateAt p s n).y≤(3*b+48)/2 := by
  rcases g with rfl|rfl
  · have := slow a c u e v;omega
  have a' : Rate (swapped (swapped p)) q k := by rw [involution];exact a
  have t := slow c a' (Height.mirror u) (b:=b) ⟨e.2,e.1⟩ v
  simp only [Route.swapped_run] at t
  simp only [exchange] at t
  omega

theorem fast (u : First.atStep p s h) (e : covers s b) (a : pair p)
    (g : Height.deadline m (b*2+25)≤h) : ∃ q r, Rate p q 1 ∧ Rate (swapped p) r 1 := by
  obtain ⟨x,y⟩ := e
  obtain ⟨t,l,x0,y0⟩ := Height.simultaneous u (b:=b*2+25) ⟨by omega,by omega⟩ g
  obtain ⟨q,r,k,j,d,f⟩ := rates u a l (by omega) (by omega)
  by_cases w : k=2 ∨ j=2
  · have := contract d f u ⟨x,y⟩ l w
    omega
  have := d.values
  have := f.values
  exact ⟨q,r,by rwa [show k=1 by omega] at d,by rwa [show j=1 by omega] at f⟩

end Rule30.Two.Column.Path.Transfer
