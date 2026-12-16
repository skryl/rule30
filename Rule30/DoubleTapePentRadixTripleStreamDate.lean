import Rule30.DoubleTapePentRadixTripleStreamSimulation

/-! Exactly which station visits are empty, for any stream, with no
assumption on bits appearing after the first failure. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Pair (bits)

namespace Schedule

def wait (p : Schedule) (m : Nat) := if p.v m then 3 else if p.u m then 2 else 1
def due (p : Schedule) (m : Nat) := 3*m+p.wait m
def dead (p : Schedule) (k : Nat) := ∃m,p.test m=false ∧ p.due m≤k
def failure (p : Schedule) (m : Nat) := p.test m=false ∧ ∀i,i<m → p.test i=true

variable (p : Schedule)

theorem interval (m : Nat) : 3*m<p.due m ∧ p.due m≤3*m+3 := by
  unfold due wait
  split <;> first | omega | split <;> omega

theorem window (m r : Nat) (l : r<3) :
    p.dead (3*m+r) ↔ p.live m=false ∨ p.test m=false ∧ p.wait m≤r := by
  rw [p.prior]
  constructor
  · rintro ⟨n,h,a⟩
    have q := p.interval n
    by_cases t : n=m
    · subst n
      exact Or.inr ⟨h,by unfold due at a;omega⟩
    exact Or.inl ⟨n,by omega,h⟩
  rintro (⟨n,a,h⟩|⟨h,a⟩)
  · have q := p.interval n
    exact ⟨n,h,by omega⟩
  exact ⟨m,h,by unfold due;omega⟩

theorem empty (k : Nat) : p.packet k=4 ↔ p.dead k := by
  obtain ⟨m,h|h|h⟩ : ∃m,k=3*m ∨ k=3*m+1 ∨ k=3*m+2 := ⟨k/3,by omega⟩
  · have e := p.window m 0 (by decide)
    rw [Nat.add_zero] at e
    rw [h,e,p.begin,wait]
    generalize p.live m=b
    generalize p.u m=u
    generalize p.v m=v
    generalize p.test m=c
    decide +revert +kernel
  · rw [h,p.window m 1 (by decide),p.written,live,wait]
    generalize p.live m=b
    generalize p.u m=u
    generalize p.v m=v
    generalize p.test m=c
    decide +revert +kernel
  rw [h,p.window m 2 (by decide),p.moved,live,wait]
  generalize p.live m=b
  generalize p.u m=u
  generalize p.v m=v
  generalize p.test m=c
  decide +revert +kernel

theorem first {m : Nat} (a : p.failure m) (k : Nat) : p.dead k ↔ p.due m≤k := by
  constructor
  · rintro ⟨n,h,l⟩
    by_cases b : n<m
    · exact (Bool.false_ne_true (h.symm.trans (a.2 n b))).elim
    by_cases e : n=m
    · rwa [e] at l
    have v := p.interval m
    have w := p.interval n
    omega
  exact fun q => ⟨m,a.1,q⟩

end Schedule

variable {x : Row} {p : Schedule} {m : Nat}

theorem Installed.dates (s : Installed x p) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ p.dead k) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ p.dead k) := by
  simp only [←p.empty]
  exact ⟨Station.Ready.vertical s t,Station.Ready.spatial s t⟩

theorem Installed.first (s : Installed x p) (a : p.failure m) : Tag.Alarm x (anchor (p.due m)) := by
  intro t
  have h := s.dates t
  have e : (∃k,t=anchor k ∧ p.dead k) ↔ ∃j,t=anchor (p.due m)+period*j := by
    constructor
    · rintro ⟨k,u,v⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((p.first a _).mp v)
      exact ⟨j,by unfold anchor at *;rw [Nat.mul_add] at u;omega⟩
    rintro ⟨j,v⟩
    exact ⟨p.due m+j,by unfold anchor at *;rw [Nat.mul_add];omega,(p.first a _).mpr (by omega)⟩
  exact ⟨h.1.trans e,h.2.trans e⟩

theorem Installed.quiet (s : Installed x p) (a : ∀m,p.test m=true) : Tag.Quiet x := by
  intro t
  have h := s.dates t
  have no : ¬∃k,t=anchor k ∧ p.dead k := by
    rintro ⟨k,_,m,b,_⟩
    exact Bool.false_ne_true (b.symm.trans (a m))
  exact ⟨fun q => no (h.1.mp q),fun q => no (h.2.mp q)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
