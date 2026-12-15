import Rule30.CompassTridentExact

/-!
All labels and times are preserved at every reading. Synchronization is
a proof relation at search boundaries, with no transformation of the
input or any physical marker between searches.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open ForwardBounce (Desk)
open Queue (budget)

def Step (d : Nat) (a : Desk) (v : Bank) (b : Desk) (w : Bank) (i : Nat) :=
  ∃ m n, Run a.scene v m n b.scene w ∧ a.lag+m=b.lag ∧
    budget d a.time+n=budget d b.time ∧ w.shade.val=i

def Sync (s : Trestle.Bank) (v : Bank) := Fresh s ∧ pack s=v

inductive Read (d : Nat) : Desk → Bank → Option Bool → Desk → Bank → Prop
  | one {a v b w} : Step d a v b w 1 → Read d a v (some true) b w
  | zero {a v b w c z} : Step d a v b w 2 → Step d b w c z 1 → Read d a v (some false) c z
  | empty {a v b w c z} : Step d a v b w 2 → Step d b w c z 4 → Read d a v none c z

variable {d i : Nat} {a b : Desk} {s t : Trestle.Bank} {v w : Bank} {bit : Option Bool}

theorem initial_sync (d : Nat) : Sync (Trestle.initialBank d) (initial d) := init d

theorem Sync.step (h : Sync s v) (f : Trestle.Step d a s b t i) :
    ∃ w, Step d a v b w i ∧ Sync t w := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨m,n,r,u,g,e⟩ := f
  obtain ⟨l,q⟩ := transfer j r
  exact ⟨pack t,⟨m,n,q,u,g,e⟩,l,rfl⟩

theorem Sync.step' (h : Sync s v) (f : Step d a v b w i) :
    ∃ t, Trestle.Step d a s b t i ∧ Sync t w := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨m,n,r,u,g,e⟩ := f
  obtain ⟨t,q,l,rfl⟩ := (same j).mp r
  exact ⟨t,⟨m,n,q,u,g,e⟩,l,rfl⟩

theorem Sync.read (h : Sync s v) (f : Trestle.Read d a s bit b t) :
    ∃ w, Read d a v bit b w ∧ Sync t w := by
  cases f with
  | one f =>
    obtain ⟨_,u,g⟩ := h.step f
    exact ⟨_,.one u,g⟩
  | zero f q =>
    obtain ⟨_,u,g⟩ := h.step f
    obtain ⟨_,z,k⟩ := g.step q
    exact ⟨_,.zero u z,k⟩
  | empty f q =>
    obtain ⟨_,u,g⟩ := h.step f
    obtain ⟨_,z,k⟩ := g.step q
    exact ⟨_,.empty u z,k⟩

theorem Sync.read' (h : Sync s v) (f : Read d a v bit b w) :
    ∃ t, Trestle.Read d a s bit b t ∧ Sync t w := by
  cases f with
  | one f =>
    obtain ⟨_,u,g⟩ := h.step' f
    exact ⟨_,.one u,g⟩
  | zero f q =>
    obtain ⟨_,u,g⟩ := h.step' f
    obtain ⟨_,z,k⟩ := g.step' q
    exact ⟨_,.zero u z,k⟩
  | empty f q =>
    obtain ⟨_,u,g⟩ := h.step' f
    obtain ⟨_,z,k⟩ := g.step' q
    exact ⟨_,.empty u z,k⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
