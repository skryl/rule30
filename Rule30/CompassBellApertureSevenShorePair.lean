import Rule30.CompassBellApertureSevenShoreOrbit

namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner)

def extent (n m : Nat) := 2*n+2*m+6

theorem fit (n m : Nat) : Window (pair n m) (2*n) (extent n m) := by
  refine ⟨by unfold extent;omega,fun i u => if_pos (by omega),?_⟩
  intro i h
  unfold extent at h
  simp [pair,show ¬i≤ -2*↑n by omega,show i≠2*↑m+3 by omega]

def source (k n m : Nat) := Stable machine (pair n m) (2*n) (extent n m) k

theorem comparison {k n m : Nat} (p : extent n m≤2^k) :
    Halts CTS.next (scanner machine).Mark (source k n m) ↔ m≤n :=
  ((fit n m).correspondence p).trans (prepared n m).test

theorem first {k n m : Nat} (p : extent n m≤2^k) (u : m≤n) :
    let y := iterateSource CTS.next (source k n m)
    ∃ r : Nat → Nat,(∀ t v,t<v → r t<r v) ∧
      (∀ t<2*m,Well.Fires machine false (y (r t))) ∧
      (scanner machine).Mark (y (r (2*m))) ∧
      ∀ i<r (2*m),¬(scanner machine).Mark (y i) := by
  obtain ⟨h,r,v⟩ := (fit n m).everyTick p
  obtain ⟨z,f⟩ := (prepared n m).first u
  refine ⟨r,v.order,?_,(v.hits _).mpr ⟨_,rfl,z⟩,?_⟩
  · intro t a
    obtain ⟨x,y,w⟩ := f t a
    have q := ((v.2.2 t).2.2.2.1 (by simp [query,x,y])).2.2.2.1
    rw [w] at q
    exact q
  intro i a q
  obtain ⟨t,rfl,l⟩ := (v.hits i).mp q
  apply (f t ?_).silent l
  by_cases e : t=2*m
  · subst t;omega
  by_cases g : 2*m<t
  · have := v.order _ _ g;omega
  omega

end Rule30.Watched.Control.Seven.Edge.Shore
