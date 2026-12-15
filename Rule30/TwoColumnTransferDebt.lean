import Rule30.TwoColumnTransferCost

/-!
Crossing successively higher thresholds forces the weighted
total through different low-Y states at the same X increment.
The positive-X pumping lemma allows at most two such states.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

def over (p : Table m) (q : Label m) (k : Nat) (s : State m) (i T : Nat) :=
  low q k (stateAt p s i) ∧ T<cost k (stateAt p s i)+2 ∧
    ∀ t, t≤i → cost k (stateAt p s t)≤T+2

theorem breach (a : Rate p q k) (c : Rate (swapped p) r j) (u : First.atStep p s h)
    (v : n≤h) (l : ∀ t, t<n → 0<(stateAt p s t).x) (w : cost k s≤T)
    (b : T+2<cost k (stateAt p s n)) : ∃ i, i<n ∧ over p q k s i T := by
  induction n using Nat.strongRecOn generalizing s h with
  | ind n ih =>
    have x : 0<n := by
      cases n
      · change T+2<cost k s at b;omega
      omega
    have h1 : 1<h := by
      by_cases g : 1<h
      · exact g
      rw [show n=1 by omega] at b
      change T+2<cost k (step p s) at b
      rcases a.values with rfl|rfl <;> cases e : p s.pc <;>
        simp [cost,step,e] at w b <;> (try split at b <;> simp at b) <;> omega
    obtain ⟨d,r0,f,g⟩ := payment (s:=s) a c (l 0 x) (u.2 1 h1)
    have d0 : d≤n := by
      apply Nat.le_of_not_gt
      intro z
      have := f n z
      omega
    by_cases g0 : cost k (stateAt p s d)≤T
    · obtain ⟨i,e,m1,m2,m3⟩ := ih (n-d) (by omega) (Height.drop u (i:=d) (by omega))
        (by omega) (by
          intro i z
          rw [← Height.add]
          exact l _ (by omega)) g0 (by rw [← Height.add,Nat.add_sub_of_le d0];exact b)
      refine ⟨d+i,by omega,by rw [Height.add];exact m1,by rw [Height.add];exact m2,?_⟩
      intro t l0
      by_cases z : t<d
      · have := f _ z
        omega
      have := m3 (t-d) (by omega)
      rw [← Height.add,Nat.add_sub_of_le (by omega : d≤t)] at this
      exact this
    rcases g with g|⟨g,t⟩
    · omega
    refine ⟨0,x,g,?_,?_⟩
    · change T<cost k s+2;omega
    intro j z
    rw [show j=0 by omega]
    change cost k s≤T+2
    omega

theorem different {U : Nat} (a : Rate p q k) (u : First.atStep p s h)
    (l : ∀ t, t<n → 0<(stateAt p s t).x) (v : n≤h) (e : t<n)
    (b : over p q k s i T) (c : over p q k s t U) (d : T+4≤U) :
    (stateAt p s i).y≠(stateAt p s t).y := by
  obtain ⟨⟨bi,_⟩,_,b2⟩ := b
  obtain ⟨⟨ct,_⟩,c1,_⟩ := c
  have r : i<t := by
    apply Nat.lt_of_not_ge
    intro z
    have := b2 t z
    omega
  intro w
  have := Height.falls u r (by omega) (bi.trans ct.symm) w (fun m _ f => l m (by omega))
  specialize b2 i (Nat.le_refl _)
  rcases a.values with rfl|rfl <;> unfold cost at c1 b2 <;> omega

theorem positive (a : Rate p q k) (c : Rate (swapped p) r j) (u : First.atStep p s h)
    (v : n≤h) (l : ∀ t, t<n → 0<(stateAt p s t).x) :
    cost k (stateAt p s n)≤cost k s+10 := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨i,_,g⟩ := breach a c u v l (Nat.le_refl _) (by omega)
  obtain ⟨d,u1,f⟩ := breach a c u v l (T:=cost k s+4) (by omega) (by omega)
  obtain ⟨t,u2,e⟩ := breach a c u v l (T:=cost k s+8) (by omega) (by omega)
  have r1 := different a u l v u1 g f (by omega)
  have r2 := different a u l v u2 g e (by omega)
  have r3 := different a u l v u2 f e (by omega)
  have x := g.1.2
  have y := f.1.2
  have z := e.1.2
  have := a.values
  omega

end Rule30.Two.Column.Path.Transfer
