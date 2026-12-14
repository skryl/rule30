import Rule30.ForwardQuarterPulse

/-!
At the selected read choose an actually alternating bit, one or two
rays below the target. On every visit when it is zero, reversing that
bit alone reverses the final written value. This claim concerns a
comparison run through the end of the three-tick operation.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (flipSite)

def controlSite (y : Tape) (u : Nat) :=
  if y (u-2) then u-2 else u-1

def Trail (x : Tape) (u r : Nat) :=
  r=1 ∨ (r=2 ∧ drive (push x) u=true) ∨
    (r=3 ∧ drive (push x) u=false ∧ drive (push (push x)) u=true)

variable {x y : Tape} {u j r : Nat}

theorem control (a : drive x u=false) (b : drive y u=true) :
    let j := controlSite y u
    (j=u-1 ∨ j=u-2) ∧ x j=false ∧ y j=true := by
  simp [drive] at a b
  unfold controlSite
  split
  · rename_i h
    exact ⟨.inr rfl,a.2,h⟩
  rename_i h
  exact ⟨.inl rfl,a.1,Or.resolve_right b h⟩

theorem last_tick (h : 2≤u) (a : drive x u=false) (j : Nat) (c : j=u-1 ∨ j=u-2) :
    push (flipSite x j) u=(!push x u) := by
  rw [update _ h,update _ h,a]
  simp [drive] at a
  rcases c with rfl|rfl <;>
    simp [flipSite,drive,a.1,a.2,show u≠u-1 by omega,show u≠u-2 by omega]

theorem second_tick (h : 4≤u) (a : drive x u=false) (b : drive (push x) u=true)
    (j : Nat) (c : j=u-1 ∨ j=u-2) :
    steps (flipSite x j) 2 u=(!steps x 2 u) := by
  obtain ⟨n,e⟩ : ∃ n, u=n+4 := ⟨u-4,by omega⟩
  subst u
  change (x (n+3) || x (n+2))=false at a
  change (push x (n+3) || push x (n+2))=true at b
  change j=n+3 ∨ j=n+2 at c
  simp at a
  simp only [push,a.1,a.2] at b
  rcases c with rfl|rfl <;>
    simp [steps,push,flipSite,a.1,a.2] <;>
    cases g : x (n+4) <;> cases e : x (n+1) <;> cases f : x n <;> simp_all

theorem second_high (h : 4≤u) (a : drive x u=true) (b : drive (push x) u=false) :
    x (u-2)=true := by
  obtain ⟨n,e⟩ : ∃ n, u=n+4 := ⟨u-4,by omega⟩
  subst u
  change (x (n+3) || x (n+2))=true at a
  change (push x (n+3) || push x (n+2))=false at b
  change x (n+2)=true
  simp only [push] at b
  cases g : x (n+2) <;> cases e : x (n+1) <;> simp_all

theorem third_tick (h : 6≤u) (a : drive x u=false) (b : drive (push x) u=false)
    (c : drive (push (push x)) u=true) :
    steps (flipSite x (u-2)) 3 u=(!steps x 3 u) := by
  obtain ⟨n,e⟩ : ∃ n, u=n+6 := ⟨u-6,by omega⟩
  subst u
  change (x (n+5) || x (n+4))=false at a
  change (push x (n+5) || push x (n+4))=false at b
  change (push (push x) (n+5) || push (push x) (n+4))=true at c
  rw [show n+6-2=n+4 by omega]
  simp at a
  simp [push,a.1,a.2] at b
  simp only [push,a.1,a.2] at c
  simp [steps,push,flipSite,a.1,a.2]
  revert b c
  generalize x (n+6)=m
  generalize x (n+3)=z
  generalize x (n+2)=y
  generalize x (n+1)=v
  generalize x n=w
  revert m z y v w
  decide +kernel

theorem sensitive (h : 6≤u) (a : drive x u=false) (b : drive y u=true)
    (c : Trail x u r) (d : Trail y u r) :
    steps (flipSite x (controlSite y u)) r u=(!steps x r u) := by
  rcases c with e|⟨e,f⟩|⟨e,f,g⟩ <;> subst r
  · exact last_tick (by omega) a _ (control a b).1
  · exact second_tick (by omega) a f _ (control a b).1
  have j : drive (push y) u=false := by simp [Trail] at d;exact d.1
  rw [controlSite,if_pos (second_high (by omega) b j)]
  exact third_tick h a f g

end Rule30.ForwardQuarter
