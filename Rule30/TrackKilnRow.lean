import Rule30.TrackKilnPath

/-!
Independent source letters between blank exteriors. All 170-cell
intervals can host four successive generations on one trajectory.
Physical register positions are fixed before loading the input.
-/
namespace Rule30.TrackKiln.Unit
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 1800000

def board (w : Word) (j : Int) : Bool :=
  let i := j.toNat/170
  if 0≤j ∧ i<w.length then
    (seed (allow i) (keep i) (w[i]?.getD false)).testBit (j.toNat%170)
  else false

theorem exterior (w : Word) (j : Int) (l : j<0 ∨ base w.length≤j) :
    board w j=false := by
  unfold base at l
  simp only [board,if_neg (by omega : ¬(0≤j ∧ j.toNat/170<w.length))]

private theorem layout (l q a : Bool) (j : Nat) (e : j<170) :
    (seed l q a).testBit j=if j=123 then !a else if j=124 then a else (mask l q).testBit j := by
  have g : ∀l q a : Bool,∀j : Fin 170,(seed l q a).testBit j.val=
      if j.val=123 then !a else if j.val=124 then a else (mask l q).testBit j.val := by
    decide +kernel
  exact g l q a ⟨j,e⟩

theorem literal (w v : Word) (e : w.length=v.length) (j : Int) :
    board w j≠board v j ↔ 0≤j ∧ j.toNat/170<w.length ∧
      (j.toNat%170=123 ∨ j.toNat%170=124) ∧ w[j.toNat/170]?≠v[j.toNat/170]? := by
  simp only [board,←e]
  by_cases l : 0≤j ∧ j.toNat/170<w.length
  · rw [if_pos l,if_pos l,layout _ _ _ _ (by omega),layout _ _ _ _ (by omega),
      List.getElem?_eq_getElem l.2,List.getElem?_eq_getElem (by omega : j.toNat/170<v.length)]
    by_cases h : j.toNat%170=123
    · simp [h,l]
    by_cases g : j.toNat%170=124 <;> simp [h,g,l]
  rw [if_neg l,if_neg l]
  simp only [ne_eq,not_true_eq_false,false_iff];intro H;exact l ⟨H.1,H.2.1⟩

variable {x : Row} {i : Nat} {a : Bool} {w : Word}

theorem placed (e : w[i]?=some a) : Loaded (board w) i a := by
  intro j l
  have h : i<w.length := (List.getElem?_eq_some_iff.mp e).choose
  have p : (base i+j).toNat/170=i := by unfold base;omega
  have r : (base i+j).toNat%170=j := by unfold base;omega
  simp only [board,p,r,if_pos (show 0≤base i+j ∧ i<w.length by unfold base;omega),e]
  rfl

theorem Loaded.early (h : Loaded x i a) (u v : Switch) :
    slice (one x u) (base i+114) 12=Y (a ^^ u i) ∧
    slice (two x u v) (base i+109) 8=output (allow i) (a ^^ u i ^^ v i) := by
  obtain ⟨b,c⟩ := opening (allow i) (keep i) a (u i) (v i)
  rw [←slabRead (h.first u) 97 12 (by decide),
    show base i+↑(17:Nat)+↑(97:Nat)=base i+114 by omega] at b
  rw [←slabRead (h.second u v) 79 8 (by decide),
    show base i+↑(30:Nat)+↑(79:Nat)=base i+109 by omega] at c
  exact ⟨b,c⟩

theorem Loaded.late (h : Loaded x i a) (l : allow i=true) (u v r : Switch) :
    let b := a ^^ u i ^^ v i ^^ r i
    slice (three x u v r) (base i+83) 20=expanded b ∧
    slice (four x u v r) (base i+77) 16=result (keep i) b := by
  obtain ⟨b,c⟩ := closing (keep i) a (u i) (v i) (r i)
  rw [←slabRead (h.third l u v r) 24 20 (by decide),
    show base i+↑(59:Nat)+↑(24:Nat)=base i+83 by omega] at b
  rw [←slabRead (h.final l u v r) 0 16 (by decide),
    show base i+↑(77:Nat)+↑(0:Nat)=base i+77 by omega] at c
  exact ⟨b,c⟩

/-- The whole remaining light cone is restored, even when *all three*
switches are active. The third switch changes a single cell at +94. -/
theorem Loaded.handoff (h : Loaded x i a) (l : allow i=true) (u v r : Switch) :
    slice (three x u v r) (base i+59) 52=
      control (keep i) ++ expanded (a ^^ u i ^^ v i ^^ r i) ++ blank := by
  have t := restored (keep i) a (u i) (v i) (r i)
  rw [←slabRead (h.third l u v r) 0 52 (by decide),
    show base i+↑(59:Nat)+↑(0:Nat)=base i+59 by omega] at t
  exact t

theorem unedited (e : w[i]?=some a) :
    slice (board w) (base i+123) 8=X a ∧
    slice (run (board w) 17) (base i+114) 12=Y a ∧
    slice (run (board w) 30) (base i+109) 8=output (allow i) a ∧
    (allow i=true →
      slice (run (board w) 59) (base i+83) 20=expanded a ∧
      slice (run (board w) 77) (base i+77) 16=result (keep i) a) := by
  obtain ⟨b,c,d,f⟩ := unattended (board w)
  have h := placed e
  have t := h.early off off
  rw [b,c] at t
  simp only [off,Bool.xor_false] at t
  refine ⟨h.initial,t.1,t.2,?_⟩
  intro l
  have y := h.late l off off off
  rw [d,f] at y
  simpa only [off,Bool.xor_false] using y

end Rule30.TrackKiln.Unit
