import Rule30.QuickStopFreeSpanLimit

/-! A sensitive orbit stays sensitive after every complete wait. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

theorem Prefix.evolve (p : Prefix x y n) (l : m+t≤n) :
    Prefix (run x t) (run y t) m := by
  intro i u
  apply light_cone
  intro j _ c
  exact p _ (by omega)

theorem Boundary.shift (b : Boundary x) (s : Nat) : Boundary (run x (11*s)) := by
  apply boundary_of_rich
  intro n m
  obtain ⟨y,k,l,f,p⟩ := b.rich (n+11*s) (m+s)
  refine ⟨_,k-s,by omega,?_,p.evolve (Nat.le_refl _)⟩
  simpa only [show k-(k-s)=s by omega] using f.advance (Nat.sub_le k s)

theorem Boundary.stable (b : Boundary x) : Queue.Stable x :=
  fun t => b.1.running (k:=t+1) (fun j _ => b.2.1 j) (by omega)

theorem Prefix.neutral (p : Prefix x y n) (g : 15≤n) (a : Neutral x) : Neutral y := by
  obtain ⟨i,h⟩ := a.2
  refine ⟨fun j => (p (-↑j) (by omega)).symm.trans (a.1 j),i,?_⟩
  change low x%2^35=_ at h
  change low y%2^35=_
  rw [←h]
  apply Twenty.equal_mod
  intro j l
  rw [low_bit _ (by omega),low_bit _ (by omega),p _ (by omega)]

theorem Boundary.active (b : Boundary x) (s : Nat) : ¬Neutral (run x (11*s)) := by
  intro a
  obtain ⟨w,k,p,f⟩ := (b.shift s).2.2 15
  exact Bool.false_ne_true (((p.neutral (Nat.le_refl _) a).running.2 k).symm.trans f.2.1.1)

theorem Boundary.openAt (b : Boundary x) (s : Nat) :
    Map.settled x s=false := by
  have r := b.shift s
  have h : Map.digit (run x (11*s))≠682 := by
    intro e
    have p := Map.readProfile r.1
    rw [e] at p
    exact b.active (s+1) (by rw [Nat.mul_succ,run_add];exact Map.renew p)
  have e : Map.switch (Map.read x s)=true := (Map.unresolved r.1 h).mp r.stable 0
  rw [Map.settled,e];rfl

end Rule30.Quick.Stop.Free.Port.Span
