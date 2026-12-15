import Rule30.HiddenTileIvyBudReport

/-! Any occupied writer or child veto produces the silent
clock from the next turn onward. On the 11 input the same
holds for a single hidden-cell veto during any one hold. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)
open Twig (Strike)

variable {r : Nat → Row} {n k t d j u : Nat} {x : Row} {i : Slot}

theorem Resume.dark (g : Resume r n k false) (a : Nat) :
    r (length n*(k+1)+a) 0=signal n a := by
  rw [g.law]
  exact Ready.reference g.packet.start a

theorem Resume.alarm (g : Resume r n k false) :
    Bud.alarm r n (length n*(k+1)) := fun a _ => g.dark a

theorem Resume.clear (g : Resume r n k false) (l : length n*k≤t) :
    ¬activeWord r n t := by
  intro e
  apply e.excludes
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  have v : Ready (seed n 0) n (recovered false) := seed.ready _ _
  rw [matchParity,←count.periodic v.cyclic a,
    show length n*k+a+length n=length n*(k+1)+a by rw [Nat.mul_succ];omega]
  apply parity.equal
  intro b _
  rw [Nat.add_assoc,g.dark]
  rfl

theorem Resume.bright (g : Resume r n k true) (u : Nat) :
    activeWord r n (length n*(k+1+u)) := by
  have z := Ready.active g.packet.start u
  intro a l
  rw [Nat.mul_add,Nat.add_assoc,g.law]
  exact z a l

theorem Ready.removed (g : Ready x n i) (h : Bud.occupied x n k) (v : Strike d j) :
    alarm (veto x n k d j) n (length n*(k+1)) ∧
      ∀t,length n*k≤t → ¬activeWord (veto x n k d j) n t :=
  ⟨(g.lost h v).alarm,fun _ e => (g.lost h v).clear e⟩

theorem Ready.suppressed (g : Ready x n (recovered true)) (k : Nat) (l : u≤n) :
    alarm (swap x n k u) n (length n*(k+1)) ∧
      ∀t,length n*k≤t → ¬activeWord (swap x n k u) n t := by
  have a := g.switched k l
  rw [product.recovered] at a
  exact ⟨a.alarm,fun _ e => a.clear e⟩

theorem Ready.saved (g : Ready x n i) (h : product i=false) (k : Nat) (l : u≤n) :
    ∀v,activeWord (swap x n k u) n (length n*(k+1+v)) := by
  have a := g.switched k l
  rw [h] at a
  exact a.bright

end Rule30.HiddenTile.Ivy.Bud
