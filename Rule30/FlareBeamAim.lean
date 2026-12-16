import Rule30.FlareBeamMargin

/-! Choose the one authentic visit whose translated physical site gives both the phase of the bare Flare receiver and the exact return date on the 35-block grid. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

open HiddenTile.Ivy.Fifo (Word)
open TrackLanding (Slot)
variable {P w : Word} {H : Prop} {s : Slot}

def place (P w : Word) (i : Nat) (s : Slot) : Int :=
  36700160*(TrackLanding.site P w i s+1)

def shift (P w : Word) (i : Nat) (s : Slot) :=
  place P w i s-TrackLanding.site P w i s

private theorem congruence (a d : Int) :
    (38+36700160*(a+1)+39*(a+d))%143=124 ↔ a%143=(-4*(18-39*d))%143 := by
  rw [show 38+36700160*(a+1)+39*(a+d)=106+107*a+39*d+143*(256644*(a+1)) by omega,
    Int.add_mul_emod_self_left]
  omega

theorem phaseSlot (P w : Word) (i : Nat) :
    ∃s : Slot,∀q : Slot,
      (38+place P w i q+39*↑(TrackLanding.date P w i q))%143=124 ↔ q=s := by
  obtain ⟨s,l⟩ := TrackLanding.unique P w i (-4*(18-39*↑(TrackUniform.offset P w i)))
  refine ⟨s,fun q=>?_⟩
  have v : (TrackLanding.date P w i q:Int)=
      TrackLanding.site P w i q+↑(TrackUniform.offset P w i) := by
    rw [TrackLanding.site,TrackUniform.pin,TrackUniform.tap,TrackLanding.date]
    omega
  rw [←l q,place,v,congruence]

theorem room (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    32*↑(TrackLanding.date P w i s)+144≤place P w i s := by
  obtain ⟨f,_,g⟩ := TrackLanding.bounds h i s
  unfold place
  omega

theorem date_eq (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    TrackLanding.date P w i s+2*(place P w i s).toNat-1=TrackLanding.target P w i s := by
  have z := TrackLanding.position h i s
  unfold TrackLanding.target TrackUniform.turn place
  omega

theorem aligned (h : Latch.Emitter P w H) (i : Nat) :
    ∃s : Slot,Fits (TrackLanding.date P w i s) (place P w i s) := by
  obtain ⟨s,q⟩ := phaseSlot P w i
  exact ⟨s,by have := room h i s;omega,(q s).mpr rfl⟩

theorem extended (h : Latch.Emitter P w H) (i : Nat) (s : Slot) (z : r≤5+4*i+(i+1)/2) :
    Quiet.Beam (TrackUniform.row P w) (TrackLanding.date P w i s) (TrackLanding.site P w i s)
        (TrackTriplet.stream P w i) r := by
  refine ⟨?_,?_⟩
  · rw [TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]
  intro a l f
  unfold TrackLanding.site at l f
  have z := TrackLanding.east h i s (a:=a-↑(TrackLanding.delay P w i s)) (by omega)
  rw [Int.sub_add_cancel] at z
  rw [z]
  have v := margin P w i
  rw [TrackUniform.pin,TrackUniform.tap] at l f
  obtain ⟨n,z'⟩ := TrackUniform.openTime h i
  have b := (TrackUniform.gate P w).periodic 0 (3*i+1) n
    (a-↑(TrackLanding.delay P w i s)-↑(TrackUniform.tick P w i)) (by rw [TrackUniform.tap];omega)
  rw [Nat.zero_add,←z',←TrackUniform.actual h,Ruler.frame,Int.sub_add_cancel] at b
  rw [b,(TrackUniform.gate P w).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((TrackUniform.gate P w).e.start.after 1).2
  rw [show (TrackUniform.gate P w).e.site=0 from rfl]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
