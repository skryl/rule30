import Rule30.PentaMirrorPath

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

theorem park (g : Good D N) (k : Nat)
    (h : wall D N (date D N k)=place D N k) :
    wall D N (date D N k + length k)=place D N k := by
  refine Eq.trans (holds ?_) h
  intro i l
  have := large g
  rw [loc,h,(coords g k).1,read g _ (by unfold length at l;omega),block,if_pos l]
  split
  · unfold flash;split <;> decide
  decide

theorem speed (g : Good D N) (k : Nat) :
    let a := place D N (k+1)-place D N k
    place D N k+a=place D N (k+1) ∧
      date D N (k+1)=date D N k+length k+a ∧ length k+2*a=span D := by
  have := coords g k
  have b := coords g (k+1)
  rw [advance,next] at b
  have := large g
  have l : length k≤69538 := by unfold length;omega
  dsimp only
  omega


theorem meets (g : Good D N) (k : Nat) : wall D N (date D N k)=place D N k := by
  induction k with
  | zero => exact first g
  | succ k ih =>
    obtain ⟨p,d,s⟩ := speed g k
    rw [d]
    have e := park g k ih
    refine Eq.trans (rides ?_) (by rw [e];exact p)
    intro i h
    have a : 0<length k := by unfold length;omega
    rw [loc,e,show date D N k+length k+place D N k+2*i=due D N k+(length k+2*i)
      by have := (coords g k).1;omega,read g _ (by omega),block,
      if_neg (by omega),if_neg (by omega)]

theorem atDue (g : Good D N) (t k : Nat) :
    loc D N t=due D N k ↔ t=date D N k := by
  have a : loc D N (date D N k)=due D N k := by rw [loc,meets g,(coords g k).1]
  exact ⟨fun b => injective (b.trans a.symm),fun b => by rw [b,a]⟩


end Rule30.Penta.Mirror
