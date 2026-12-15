import Rule30.TransitBracketPlan

/-!
A sharp converse at the level of information. The test in this
direction can inspect the whole row and lag. It quantifies over
all possible silent inputs. No locality or decidability claim is
made for that test.
-/
namespace Rule30.Transit.Bracket
open Ruler (frame)

theorem shortest {p q : Nat} (pos : 0<q) (right : q≤p) (t : Nat) :
    slope p q t=q-1 ↔ p-p/q≤t ∧ t<p := by
  rw [←line (by omega),Band,Nat.sub_mul,Nat.one_mul,
    Nat.sub_add_cancel (show p≤q*p from Nat.le_mul_of_pos_left p pos),Nat.mul_comm q p]
  have low : p*q-p≤t*q ↔ p-p/q≤t := by
    have h : p-t≤p/q ↔ (p-t)*q≤p := Nat.le_div_iff_mul_le pos
    rw [Nat.sub_mul] at h
    rw [show p*q-p≤t*q ↔ p*q-t*q≤p by omega,←h,Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add,Nat.add_comm (p/q)]
  rw [low]
  exact and_congr_right fun _ => ⟨fun a => by
    by_cases v : t<p
    · exact v
    have := Nat.mul_le_mul_right q (show p≤t by omega)
    omega,fun h => Nat.mul_lt_mul_of_pos_right h pos⟩

namespace Plan

variable {α : Type} {f : Plan α} {p q m L : Nat} {x : α}

def safe (f : Plan α) (p q m : Nat) : Test := fun k c y =>
  ∀ z t, slope p q t=k → t%m=c → frame (f.row z) t=y → f.positive z

theorem phase {a b i j : Nat} (e : a+i=b+j) (h : i%m=j%m) : a%m=b%m := by
  by_cases g : j≤i
  · rw [show b=a+(i-j) by omega,Nat.add_mod,diff h g,Nat.add_zero,Nat.mod_mod]
  rw [show a=b+(j-i) by omega,Nat.add_mod,diff h.symm (by omega),Nat.add_zero,Nat.mod_mod]

theorem covered (hit : f.positive x) (pos : 0<L)
    (h : ∀ i<L, ∃ z, ¬f.positive z ∧ f.age z%m=f.age x%m ∧
      ∃ j<L, f.age x+i=f.age z+j) : f.bracket m L := by
  apply Classical.byContradiction
  intro bad
  have cross (i : Nat) (l : i<L) :
      ∃ z, ¬f.positive z ∧ f.age z%m=f.age x%m ∧
        f.age z≤f.age x ∧ f.age x+i<f.age z+L := by
    induction i with
    | zero =>
      obtain ⟨z,a,b,j,c,d⟩ := h 0 l
      exact ⟨z,a,b,by omega,by omega⟩
    | succ i ih =>
      obtain ⟨z,a,b,j,c,d⟩ := h (i+1) l
      obtain ⟨u,e,g,k,w⟩ := ih (by omega)
      by_cases r : f.age z≤f.age x
      · exact ⟨z,a,b,r,by omega⟩
      exact False.elim (bad ⟨u,x,z,e,hit,a,k,by omega,by omega,g,b⟩)
  obtain ⟨z,a,b,r,s⟩ := cross (L-1) (by omega)
  exact bad ⟨z,x,z,a,hit,a,r,by omega,by omega,b,b⟩

theorem converse (pos : 0<q) (right : q≤p) (h : ¬f.bracket m (p/q)) : f.ray p q m := by
  refine ⟨safe f p q m,?_⟩
  intro x
  constructor
  · intro hit
    apply Classical.byContradiction
    intro g
    have b : 0<p/q := Nat.div_pos right pos
    have c : p/q≤p := Nat.div_le_self _ _
    apply h
    apply covered hit b
    intro i l
    let t := p-p/q+i
    have a : slope p q t=q-1 := (shortest pos right t).mpr (by unfold t;omega)
    apply Classical.byContradiction
    intro no
    apply g
    refine ⟨t,?_⟩
    intro z u k e y
    apply Classical.byContradiction
    intro miss
    rw [a,shortest pos right] at k
    have r := absolute y
    exact no ⟨z,miss,phase r e,u-(p-p/q),by omega,by unfold t at r;omega⟩
  rintro ⟨t,u⟩
  exact u x t rfl rfl rfl

theorem sharp (f : Plan α) (m : Nat) (pos : 0<q) (right : q≤p) :
    f.ray p q m ↔ ¬f.bracket m (p/q) := by
  refine ⟨?_,converse pos right⟩
  intro h g
  exact g.excludes (by omega) (Nat.div_mul_le_self _ _) h

theorem threshold (pos : 0<q) (right : q≤p)
    (lower : f.bracket m L) (bound : ∀ {n}, f.bracket m n → L≤n) :
    f.ray p q m ↔ p<L*q := by
  rw [sharp f m pos right]
  constructor
  · intro f
    apply Classical.byContradiction
    intro g
    apply f
    obtain ⟨x,y,z,a,b,c,l,r,k,u,v⟩ := lower
    have : L≤p/q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    exact ⟨x,y,z,a,b,c,l,r,by omega,u,v⟩
  intro g e
  have := (Nat.le_div_iff_mul_le pos).mp (bound e)
  omega

end Plan
end Rule30.Transit.Bracket
