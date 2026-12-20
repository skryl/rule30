import Rule30.ComplexityLayout

/-!
Positive projection of a layered deterministic branching program
onto ordinary finite Rule 30 prediction, conditional on a family of
one-input zero triggers and their input-independent clock preparation.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {i j : Nat}

namespace Trigger
variable (g : Trigger n) (v : α → Bool)

def window (p : List (Slot α n)) : Row := fun z =>
  if g.site p-↑(g.time p)≤z ∧ z≤g.site p+↑(g.time p) then g.seed v p z else false

theorem program (w : List (Layer α n)) (pos : 0<n) :
    Rule30.run (g.window v (order w)) (g.time (order w)) (g.site (order w))=
      decide ((evaluate v w ⟨0,pos⟩).val=0) := by
  have e := g.bit v (order w) pos
  rw [←correct]
  exact Eq.trans (light_cone (fun _ h k=>if_pos ⟨h,k⟩)) e

theorem cost (w : List (Layer α n)) :
    g.time (order w)=(g.ticks+3636*(2*n+2))*(w.length*n)+13 ∧
    g.ray (order w)=16+(g.width+5308*(2*n+2))*(w.length*n)+10 := by
  simp only [time,ray,size,later,span,and_self]

theorem unsigned {budget : Nat} (l : Layout g budget) (w : List (Layer α n))
    (b : w.length*n≤budget) (z : Int) :
    (∃c : Bool,∀v : α → Bool,g.window v (order w) z=c) ∨
      (∃k : α,∀v : α → Bool,g.window v (order w) z=v k) := by
  have bound : 0+(order w).length≤budget := by simpa [size]
  by_cases e : g.site (order w)-↑(g.time (order w))≤z ∧ z≤g.site (order w)+↑(g.time (order w))
  · by_cases p : 0<z
    · exact .inl ⟨false,fun v=> by rw [window,if_pos e];exact RingScan.blank _ _ p⟩
    let zero : α → Bool := fun _=>false
    have u := fun v => l.every v zero (order w) 0 bound (prefixTape [false] Field.empty)
      (-z).toNat (w:=Machine.Fixed.supply 0 false) (fixed (Field.head false).testBit 16)
    have r (v : α → Bool) : g.window v (order w) z=
        match g.port (order w) 16 (-z).toNat with
        | some key => input v key
        | none => steps (g.board zero (order w)) 2 (-z).toNat := by
      rw [window,if_pos e,seed,RingScan.row,if_neg p]
      exact u v
    cases c : g.port (order w) 16 (-z).toNat with
    | none => exact .inl ⟨_,fun v => by rw [r,c]⟩
    | some k =>
      cases k with
      | none => exact .inl ⟨false,fun v => by rw [r,c];rfl⟩
      | some k => exact .inr ⟨k,fun v=> by rw [r,c];rfl⟩
  exact .inl ⟨false,fun v=>if_neg e⟩

end Trigger
end Rule30.Complexity.Sweep
