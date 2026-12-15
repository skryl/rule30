import Rule30.TwoColumnHeightInput

/-!
An unbounded halting reduction cannot rely solely on paths with one
counter small at every instant, even if the small counter switches.
An effective bound on the simultaneous minimum yields a finite
first-halt bound. The simulated registers themselves are unrestricted.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State)
variable {m : Nat} {p : Table m} {s : State m} {b h i : Nat}

def narrow (p : Table m) (s : State m) (h b : Nat) :=
  ∀ i, i≤h → min (stateAt p s i).x (stateAt p s i).y<b

def width (m b : Nat) := b+(m+1)*b

theorem margin (a : First.atStep p s h) (v : s.x<b) (u : narrow p s h b)
    (l : i≤h) : (stateAt p s i).x<width m b := by
  have t := limit a l (b-1) 0 b (by omega) (by
    intro j e g
    have := u j (by omega)
    omega)
  unfold width
  omega

theorem box (a : First.atStep p s h) (v : covers s b) (u : narrow p s h b)
    (l : i≤h) : covers (stateAt p s i) (width m b) := by
  refine ⟨margin a v.1 u l,?_⟩
  have f : narrow (Route.swapped p) (Route.exchange s) h b := by
    intro i t
    rw [Route.swapped_run]
    simpa only [Route.exchange,Nat.min_comm] using u i t
  have g := margin (mirror a) v.2 f l
  rw [Route.swapped_run] at g
  exact g

def deadline (m b : Nat) := (m+1)*(width m b*width m b)

theorem bounded (a : First.atStep p s h) (v : covers s b) (u : narrow p s h b) :
    h<deadline m b := by
  let w := width m b
  let data := Pool.cross (domain m w) (List.range w) Prod.mk
  let f := fun i => let t := stateAt p s i; ((t.pc,t.x),t.y)
  have g : h+1≤data.length := by
    apply size _ f
    · intro j e
      have k := box a v u (i:=j) (by omega)
      exact Pool.cross_mem _ (contains _ k.1) (List.mem_range.mpr k.2)
    intro i j e l r
    simp only [f,Prod.mk.injEq] at r
    apply distinct a e (by omega)
    calc
      _ = Config.mk (stateAt p s i).pc (stateAt p s i).x (stateAt p s i).y := rfl
      _ = _ := by rw [r.1.1,r.1.2,r.2]
  simp only [data,Pool.cross_len,volume,List.length_range,Nat.mul_assoc] at g
  exact g

theorem simultaneous (a : First.atStep p s h) (v : covers s b) (g : deadline m b≤h) :
    ∃ i, i≤h ∧ b≤(stateAt p s i).x ∧ b≤(stateAt p s i).y := by
  apply Classical.byContradiction
  intro e
  apply Nat.not_lt_of_ge g (bounded a v ?_)
  intro i l
  apply Nat.lt_of_not_ge
  intro f
  exact e ⟨i,l,by omega,by omega⟩

theorem decide_with_bound (p : Table m) (s : State m) (v : covers s b)
    (g : ∀ h, First.atStep p s h → narrow p s h b) :
    decides p s (deadline m b)=true ↔ Halts (step p) (stopped p) s := by
  rw [decides,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  rintro ⟨i,u⟩
  obtain ⟨j,_,a⟩ := (First.early p s i).mpr ⟨i,Nat.le_refl _,u⟩
  exact ⟨j,List.mem_range.mpr (bounded a v (g j a)),a.1⟩

end Rule30.Two.Column.Path.Height
