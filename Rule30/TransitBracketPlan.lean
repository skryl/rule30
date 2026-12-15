import Rule30.TransitBracketGeometry

/-!
An alarm is impossible if a positive preparation lies between two
silent preparations with matching clock phase and a short enough
gap. The three installations are translated ages of one seed.
-/
namespace Rule30.Transit.Bracket
open Ruler (frame)

structure Plan (α : Type) where
  seed : Row
  edge : ∃ o, Center.Edge seed o
  age : α → Nat
  row : α → Row
  prepared : ∀ x, row x=frame seed (age x)
  positive : α → Prop

namespace Plan

variable {α : Type} (f : Plan α)

def window (p q W m : Nat) :=
  ∃ A : Test, ∀ x, f.positive x ↔ across p q W m A (f.row x)

def ray (p q m : Nat) :=
  ∃ A : Test, ∀ x, f.positive x ↔ sees (slope p q) m A (f.row x)

/-- Witnesses may coincide. If a positive and a silent preparation
have the same age, that pair alone suffices at zero width. -/
def bracket (m L : Nat) :=
  ∃ x y z, ¬f.positive x ∧ f.positive y ∧ ¬f.positive z ∧
    f.age x≤f.age y ∧ f.age y≤f.age z ∧ f.age z≤f.age x+L ∧
    f.age x%m=f.age y%m ∧ f.age z%m=f.age y%m

variable {f : Plan α} {x y : α} {p q W m L : Nat}

theorem shift (h : f.age x≤f.age y) :
    frame (f.row x) (f.age y-f.age x)=f.row y := by
  rw [f.prepared,f.prepared,←Ruler.add,Nat.add_sub_cancel' h]

theorem diff {u v : Nat} (eq : u%m=v%m) (le : v≤u) : (u-v)%m=0 := by
  by_cases zero : m=0
  · rw [zero,Nat.mod_zero,Nat.mod_zero] at eq
    rw [eq,Nat.sub_self,Nat.zero_mod]
  have c (n : Nat) (h : n%m=u%m) : (n+(m-u%m))%m=0 := by
    have := Nat.mod_lt u (show 0<m by omega)
    rw [←Nat.mod_add_mod n,h,Nat.add_sub_cancel' (by omega),Nat.mod_self]
  have e : (v+(m-u%m)+(u-v))%m=0 := by
    rw [show v+(m-u%m)+(u-v)=u+(m-u%m) by omega]
    exact c u rfl
  rw [←Nat.mod_add_mod _ m,c v eq.symm,Nat.zero_add] at e
  exact e

theorem only (e : 0<p) : f.window p q p m ↔ f.ray p q m := by
  simp only [window,ray,narrow e]

theorem bracket.reject (h : f.bracket m L) (l : L*q≤W) : ¬f.window p q W m := by
  obtain ⟨x,y,z,a,b,c,r,s,u,v,w⟩ := h
  rintro ⟨A,d⟩
  have o : (f.age y-f.age x+(f.age z-f.age y))*q≤W :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) l
  rcases shifted (shift r) (shift s) o (diff v.symm r) (diff w s) ((d y).mp b) with g|g
  · exact a ((d x).mpr g)
  exact c ((d z).mpr g)

theorem bracket.excludes (h : f.bracket m L) (e : 0<p) (l : L*q≤p) : ¬f.ray p q m :=
  fun g => h.reject l ((only e).mpr g)

theorem absolute {i j : Nat} (e : frame (f.row x) i=frame (f.row y) j) :
    f.age x+i=f.age y+j := by
  rw [f.prepared,f.prepared,←Ruler.add,←Ruler.add] at e
  obtain ⟨o,a⟩ := f.edge
  have later (t : Nat) : Center.Edge (frame f.seed t) (o-2*t) := by
    constructor
    · rw [frame,show o-2*↑t+↑t=o-↑t by omega]
      exact (a.after t).1
    intro k b
    exact (a.after t).2 _ (by omega)
  have r := later (f.age x+i)
  have s := later (f.age y+j)
  rw [e] at r
  have g : ∀ {u v : Int} {z : Row}, Center.Edge z u → Center.Edge z v → u≤v := by
    intro u v z a b
    by_cases h : u≤v
    · exact h
    have t := a.2 v (by omega)
    rw [b.1] at t;contradiction
  have := g r s
  have := g s r
  omega

end Plan
end Rule30.Transit.Bracket
