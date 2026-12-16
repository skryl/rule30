import Rule30.QueueVetoFuseTrackVelocityWalk

/-! All contacts with a speed-one band lie in two bounded time
windows. No initial setup, clock, phase or eastern background is
assumed. There is no need to bound the gap between the windows. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {a b d p q r : Int} {t u : Nat}

theorem asSpot (h : History.Edge x a p) : History.Spot x (p-a) a := by
  unfold History.Spot
  rwa [Int.sub_add_cancel]

/-- In any triple of first-disagreement events, the first segment
was fast or the second segment can gain at most 164 sites. -/
theorem triple (h : History.Edge x a p) (f : History.Edge (run x t) b q)
    (g : History.Edge (run x (t+u)) d r) :
    26*↑t≤3*(b-a)+3455 ∨ d≤b+164 := by
  by_cases z : 26*↑t≤3*(b-a)+3455
  · exact .inl z
  right
  rw [run_add] at g
  obtain ⟨j,l,v⟩ := obtainFit (asSpot g)
  apply slow (asSpot f) l v
  intro i e w
  exact Nat.le_of_not_gt (fun k => z (fast (asSpot h) e w k))

def Contact (x : Row) (r : Int) (w t : Nat) :=
  ∃ a p,History.Edge (run x t) a p ∧ r+↑t≤a ∧ a≤r+↑t+↑w

def early (w : Nat) := (3455+3*w)/23

theorem three {n m k w : Nat} (a : Contact x r w n)
    (b : Contact x r w m) (c : Contact x r w k)
    (u : n≤m) (v : m≤k) :
    m≤n+early w ∨ k≤m+164+w := by
  obtain ⟨s,p,h,l₁,u₁⟩ := a
  obtain ⟨d,q,f,l₂,u₂⟩ := b
  obtain ⟨y,z,g,l₃,u₃⟩ := c
  have e := triple (x:=run x n) (t:=m-n) (u:=k-m) h
    (b:=d) (q:=q) (d:=y) (r:=z)
    (by rw [←run_add,Nat.add_sub_of_le u];exact f)
    (by rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le u,Nat.add_sub_of_le v];exact g)
  unfold early
  omega

private theorem least {f : Nat → Prop} (g : ∃ n,f n) :
    ∃ n,f n ∧ ∀ j,f j→n≤j := by
  obtain ⟨n,h⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j,j<n ∧ f j
    · obtain ⟨j,l,w⟩ := e
      exact ih j l w
    exact ⟨n,h,fun j y => Nat.le_of_not_gt (fun u => e ⟨j,u,y⟩)⟩

theorem windows (x : Row) (r : Int) (w : Nat) :
    ∃ n m : Nat, n+early w<m ∧ ∀ t,Contact x r w t →
      (n≤t ∧ t≤n+early w) ∨ (m≤t ∧ t≤m+164+w) := by
  by_cases p : ∃ n,Contact x r w n
  · obtain ⟨n,f,s⟩ := least p
    by_cases q : ∃ m,n+early w<m ∧ Contact x r w m
    · obtain ⟨m,⟨l,h⟩,y⟩ := least q
      refine ⟨n,m,l,?_⟩
      intro t g
      by_cases e : n+early w<t
      · have u := y t ⟨e,g⟩
        have v := three f h g (by omega) u
        exact .inr ⟨u,by omega⟩
      exact .inl ⟨s _ g,by omega⟩
    exact ⟨n,n+early w+1,by omega,fun t g =>
      .inl ⟨s _ g,Nat.le_of_not_gt (fun l => q ⟨t,l,g⟩)⟩⟩
  exact ⟨0,early w+1,by omega,fun t g => (p ⟨t,g⟩).elim⟩

end Rule30.QueueVeto.FuseTrack.Velocity
