import Rule30.PentaTollSwiftWakeBellPeriod

/-!
Every actual doubling forces recurring reports at every stationary
comparison. The ray eight cells to the west has the previous period
while the new ray complements after that period. At one of those two
dates they must disagree. A separate one-cell comparison on the new
ray changes a specific input of the same stationary detector.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray)
open ZeroReturn
set_option Elab.async false
set_option maxHeartbeats 2300000

def Contact (x : Row) (i j : Int) (s p : Nat) :=
  ∀ t,s≤t → j-↑t≤i-9 →
    ∃ v,(v=t ∨ v=t+p) ∧
      let q := j-↑v
      let d := (i-9-q).toNat
      mismatch (run x v) q ∧
      (∃ a,v≤a ∧ a≤v+(i-q).toNat ∧ alarm (run x a) i) ∧
      let observed := channels (run x (v+d)) i
      channels (run (invert (run x v) q) d) i=(observed.1,!observed.2)

def Dynamic (x : Row) (c : State) :=
  (∀ n,Exact x (c.rounds x n)) ∧
  (∀ bound,∃ k,∀ n,k≤n → bound<(c.rounds x n).width) ∧
  ∀ k bound,∃ n,k≤n ∧
    let u := c.rounds x n
    let v := u.next x
    bound<u.width ∧ parity u.output=true ∧ v.width=2*u.width ∧
    ∀ i,Contact x i v.site v.tick u.width

variable {x : Row} {u : State}

theorem previous (h : u.Ready x) :
    Repeats x ((u.next x).site-8) (u.next x).tick u.width := by
  have v := ((event u.positive u.word h).2.1.left 7).2
  intro t a
  have pos : (u.next x).site-8=
      u.site+↑(distance u.positive u.word)-↑(7:Nat) := by
    unfold State.next State.len
    dsimp
    omega
  rw [pos,v (t+u.width) (Nat.le_trans a (Nat.le_add_right _ _)),v t a]
  exact Word.period _ _

theorem trigger (h : u.Ready x) (g : parity u.output=true) (i : Int) :
    Contact x i (u.next x).site (u.next x).tick u.width := by
  let j := (u.next x).site
  intro t a l
  have d : ∃ v,(v=t ∨ v=t+u.width) ∧ ray x v j≠ray x v (j-8) := by
    by_cases e : ray x t j=ray x t (j-8)
    · refine ⟨t+u.width,.inr rfl,?_⟩
      rw [previous h t a,complement h g a,e]
      simp [j]
    exact ⟨t,.inl rfl,e⟩
  obtain ⟨v,r,b⟩ := d
  have w : j-↑v≤i-9 := by unfold j;rcases r with rfl|rfl <;> omega
  refine ⟨v,r,(mismatchAt x v j).mpr b,forced b (by omega),?_⟩
  dsimp only
  rw [run_add]
  exact changes _ w

theorem dynamic (h : Exact x u) {j : Int} (bad : Defect x j 8) : Dynamic x u := by
  refine ⟨h.round,h.1.grows bad,fun k b => ?_⟩
  obtain ⟨a,g⟩ := h.1.grows bad b
  obtain ⟨n,l,z,d⟩ := h.1.doubles bad (a+k)
  exact ⟨n,by omega,g n (by omega),z,d,trigger (h.round n).1 z⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
