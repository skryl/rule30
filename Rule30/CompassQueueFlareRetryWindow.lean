import Rule30.CompassQueueFlareRetryAnchor

/-! Nine stationary sites give two possible exposures,
even with a completely arbitrary upper continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Quick.Seven.Library.Steer (base)

def picks : List (Nat × Bool) :=
  [(15,false),(17,false),(18,true),(21,false),(28,false),
   (35,false),(58,false),(68,true),(74,true)]

def Gate (x : Row) := ∀ p∈picks,x ↑p.1=p.2

def possible (t : Nat) := picks.all fun p =>
  decide (t/11+32≤p.1+t%11) || (lane (t/11) (t%11) p.1==p.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem early : ∀ t : Fin 935,possible t.val=true → t.val=0 ∨ t.val=790 := by
  decide +kernel

theorem blanket : ∀ d : Fin 137,
    picks.all (fun p => base (↑p.1-↑d.val)==p.2)=false := by decide +kernel

variable {x : Row} {t : Nat}

theorem only (g : Wind x t) (h : Gate x) : t=0 ∨ t=790 := by
  by_cases z : t<935
  · apply early ⟨t,z⟩
    rw [possible,List.all_eq_true]
    intro p hp
    rw [Bool.or_eq_true_iff,decide_eq_true_eq,beq_iff_eq]
    rcases Nat.lt_or_ge (p.1+t%11) (t/11+32) with e|e
    · exact .inr ((g.2 _ e).symm.trans (h p hp))
    exact .inl e
  let j : Int := ↑(t/11:Nat)+25*↑(t%11:Nat)
  have q := blanket ⟨(j%137).toNat,by omega⟩
  have w : picks.all (fun p => base (↑p.1-↑(j%137).toNat)==p.2)=true := by
    rw [List.all_eq_true]
    intro p hp
    have r : p.1≤74 := by
      have e : picks.all (fun p => decide (p.1≤74))=true := by decide
      exact of_decide_eq_true ((List.all_eq_true.mp e) p hp)
    have y := (g.2 p.1 (by omega)).symm.trans (h p hp)
    rw [lane,if_pos (by omega)] at y
    rw [beq_iff_eq,base,show (↑p.1-↑(j%137).toNat:Int)%137=(↑p.1-j)%137 by omega]
    exact y
  exact False.elim (Bool.false_ne_true (q.symm.trans w))

theorem openAt (g : Wind x 790) : Gate x := by
  have ok : picks.all (fun p => decide (p.1+790%11<790/11+32) &&
      (lane (790/11) (790%11) p.1==p.2))=true := by decide +kernel
  intro p hp
  have f := List.all_eq_true.mp ok p hp
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at f
  exact (g.2 _ f.1).trans f.2

theorem contact (h : Gate x) : x 74=true := h (74,true) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
