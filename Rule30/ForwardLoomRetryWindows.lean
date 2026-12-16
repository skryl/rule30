import Rule30.ForwardLoomRetryResolve

/-! The vertical detector has no extra occurrences, even across
arbitrarily many erasures. A short window that differs from the
unedited trace agrees throughout with a single live reference. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

variable {x y : Row} {p e : Gate} {k d t : Nat} {i j : Mode}

theorem Loaded.window (g : Loaded x d p i) (a : Faults d p e)
    (h : Loaded y d p j) (w : Live j) (t : Nat) :
    (∀r,r<4096 → trial x e (t+r) sensor=run x (t+r) sensor) ∨
    (∀r,r<4096 → trial x e (t+r) sensor=run y (t+r) sensor) := by
  by_cases q : ∀r,r<4096 → trial x e (t+r) sensor=run x (t+r) sensor
  · exact Or.inl q
  right
  intro r l
  apply Decidable.byContradiction
  intro b
  obtain ⟨k,u,v,_⟩ := (g.cancel a h w _).mp b
  apply q
  intro m z
  apply Decidable.byContradiction
  intro c
  obtain ⟨n,r',s,_⟩ := (g.change a _).mp c
  have t' : n=k := by unfold stride at r' u;omega
  simp [available,←t',s] at v

theorem Loaded.vertical (g : Loaded x d p i) (a : Faults d p e) (t : Nat) :
    Bobbin.vertical (trial x e) t ↔ dates d (available p e) i t := by
  have h := installed d p .x
  have w : Live .x := Or.inl rfl
  have e' : dates d (available p e) i t ↔
      trial x e (t+486) sensor≠run (sample d p .x) (t+486) sensor := by
    rw [g.cancel a h w]
    unfold dates missing
    simp only [show ∀k,t+486=stride*k+1438 ↔ t=stride*k+952 from by intro k;omega]
  rw [e']
  rcases g.window a h w t with b|b
  · have u : Bobbin.vertical (trial x e) t ↔ found x t := by
      constructor
      · exact fun q r l => (b r l).symm.trans (q r l)
      exact fun q r l => (b r l).trans (q r l)
    rw [u,b _ (by decide),←g.heartbeat h w,(g.alarm t).1,(g.alarm t).2]
  rw [b _ (by decide)]
  refine iff_of_false (fun z => ?_) (by simp)
  exact (h.live w t).1 (fun r l => (b r l).symm.trans (z r l))

def FirstTrial (x : Row) (e : Gate) (t : Nat) :=
  Bobbin.vertical (trial x e) t ∧ detector.fires (trial x e t) ∧
  ∀s,s<t → ¬Bobbin.vertical (trial x e) s ∧ ¬detector.fires (trial x e s)

theorem Loaded.unchanged (g : Loaded x d p i) (a : Faults d p e) (w : Live i) (t : Nat) :
    trial x e t sensor=run x t sensor ∧
    ¬Bobbin.vertical (trial x e) t ∧ ¬detector.fires (trial x e t) := by
  rw [g.vertical a,g.spatial a,and_self]
  refine ⟨?_,?_⟩
  · apply Decidable.byContradiction
    intro z
    obtain ⟨m,_,_,v⟩ := (g.change a _).mp z
    exact persistent w _ _ ((g.sends m).mp v)
  rintro ⟨m,_,_,v⟩
  exact persistent w _ _ v

theorem Loaded.retry (g : Loaded x d p .w) (a : Faults d p e)
    (l : Next (available p e) (halt d) k) : FirstTrial x e (stride*k+952) := by
  have h := installed d (available p e) .w
  have b := (h.first l).1
  simpa only [First,FirstTrial,g.vertical a,g.spatial a,fun t => (h.alarm t).1,
    fun t => (h.alarm t).2] using b

theorem Loaded.reliable (g : Loaded x d p .w) (a : Faults d p e)
    (l : Fair (available p e)) :
    ∃k,Next (available p e) (halt d) k ∧ FirstTrial x e (stride*k+952) := by
  obtain ⟨k,b⟩ := l.next (halt d)
  exact ⟨k,b,g.retry a b⟩

end Rule30.ForwardLoom.Retry
