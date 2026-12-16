import Rule30.FlareBeamAim

/-! Translate the unmodified literal moving source. All commands through the appointment, on all 143 visits each, remain on the same orbit. -/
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

def east (x : Row) (d : Int) : Row := fun z => x (z-d)

theorem translate (x : Row) (d : Int) (t : Nat) (i : Int) :
    run (east x d) t i=run x t (i-d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,show i-1-d=i-d-1 by omega,
      show i+1-d=i-d+1 by omega]

def launchRow (P w : Word) (i : Nat) (s : Slot) :=
  east (TrackUniform.row P w) (shift P w i s)

def mount (P w : Word) (i : Nat) (s : Slot) :=
  install (launchRow P w i s) (TrackLanding.date P w i s) (place P w i s)

theorem live (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    Quiet.Beam (launchRow P w i s) (TrackLanding.date P w i s) (place P w i s)
        (TrackTriplet.stream P w i) 5 := by
  have e := extended (r:=5) h i s (by omega)
  unfold launchRow
  refine ⟨?_,?_⟩
  · rw [translate,shift,show place P w i s-(place P w i s-TrackLanding.site P w i s)=
      TrackLanding.site P w i s by omega]
    exact e.1
  intro j g y
  rw [translate,shift]
  exact e.2 _ (by omega) (by omega)

theorem retained (P w : Word) (i : Nat) (s : Slot) (u : Nat) (j : Int)
    (z : (TrackUniform.gate P w).tap (3*i+1)≤j) :
    run (mount P w i s) u (j+↑u+shift P w i s)=
    run (TrackUniform.row P w) u (j+↑u) := by
  have k : TrackLanding.site P w i s=(TrackUniform.gate P w).tap (3*i+1)+
      ↑(TrackLanding.date P w i s) := by
    rw [TrackLanding.site,TrackUniform.pin,TrackLanding.date]
    omega
  rw [mount,rays _ _ _ _ _ (by unfold shift;omega),launchRow,translate,Int.add_sub_cancel]

theorem preserved (h : Latch.Emitter P w H) (v : j≤i) (s q : Slot) :
    run (mount P w i s) (TrackLanding.date P w j q)
      (TrackLanding.site P w j q+shift P w i s)=TrackTriplet.stream P w j := by
  have z : (TrackUniform.gate P w).tap (3*i+1)≤(TrackUniform.gate P w).tap (3*j+1) := by
    rcases Nat.eq_or_lt_of_le v with rfl|l
    · exact Int.le_refl _
    exact Int.le_of_lt ((TrackUniform.gate P w).decreasing (by omega))
  have k : TrackLanding.site P w j q=(TrackUniform.gate P w).tap (3*j+1)+
      ↑(TrackLanding.date P w j q) := by
    rw [TrackLanding.site,TrackUniform.pin,TrackLanding.date]
    omega
  rw [k,retained _ _ _ _ _ _ z,←k,TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]

theorem left (v : Fits (TrackLanding.date P w i s) (place P w i s)) :
    ∀j<13,mount P w i s j=bit (38+j) := by
  have g : Base (mount P w i s) 13 51 := v.exterior (holds (launchRow P w i s) _ _) (Nat.zero_le _)
  intro j l
  rw [g _ l,show 51+(j-13)=38+j by omega]

theorem right (P w : Word) (i : Nat) (s : Slot)
    (j : Int) (l : TrackOrigin.endAt (Latch.table P) (TrackUniform.pack w)+shift P w i s<j)
    (u : place P w i s-↑(TrackLanding.date P w i s)≤j) : mount P w i s j=false := by
  rw [mount,install,if_neg (by omega),launchRow,east,TrackUniform.row,TrackOrigin.literalRow]
  exact TrackOrigin.tail _ _ _ (by unfold TrackOrigin.endAt at l;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
