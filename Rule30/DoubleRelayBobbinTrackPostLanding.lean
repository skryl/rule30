import Rule30.DoubleRelayBobbinTrackPostJoin
import Rule30.TrackLandingOrder

/-! Use the source's actual delivery position, with no translation.
Every literal input cell and every preceding command ray remain
unchanged. The chosen rank itself continues unchanged for all time. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Landing
open TrackLanding (Slot site date)
open TrackUniform (row gate tap bit)
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (i : Nat) (a : Slot) (y : Row)

def hops (P w : Word) (i : Nat) (a : Slot) := (site P w i a-164).toNat
def installed (P w : Word) (i : Nat) (a : Slot) :=
  mount (row P w) (date P w i a) (hops P w i a) y

variable (h : Latch.Emitter P w H)
include h

theorem placed : here (hops P w i a)=site P w i a := by
  have g := (TrackLanding.bounds h i a).1
  have e : 0<TrackUniform.stepSize P w i :=
    Nat.mul_pos ((gate P w).e.positive _) (Nat.two_pow_pos _)
  unfold here hops
  omega

theorem aperture : start (date P w i a) (hops P w i a)=(gate P w).tap (3*i+1) := by
  rw [start,placed i a h,site,date,TrackUniform.pin]
  omega

theorem upper (s : Nat) (j : Int) (l : (gate P w).tap (3*i+1)+↑s≤j) :
    run (installed y P w i a) s j=run (row P w) s j := by
  apply keep
  rwa [aperture i a h]

theorem literal (j : Int) (g : 0≤j) : installed y P w i a j=row P w j := by
  have t := TrackUniform.margin P w i
  exact upper i a y h 0 j (by rw [tap];omega)

theorem right :
    ∃m : Nat,∀j : Int,↑m<j → installed y P w i a j=false := by
  refine ⟨(TrackOrigin.tag (Latch.table P) (TrackUniform.pack w)).length+1,?_⟩
  intro j l
  rw [literal i a y h j (by omega),row,TrackOrigin.literalRow]
  exact TrackOrigin.tail _ _ _ (by omega)

theorem command (j s : Nat) (l : j≤i) :
    run (installed y P w i a) s ((gate P w).tap (3*j+1)+↑s)=
    run (row P w) s ((gate P w).tap (3*j+1)+↑s) := by
  apply upper i a y h
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · omega
  have v := (gate P w).decreasing (show 3*j+1<3*i+1 by omega)
  omega

theorem scheduled (j : Nat) (l : j≤i+1) :
    TrackUniform.schedule P w (installed y P w i a) j=TrackUniform.schedule P w (row P w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [TrackUniform.schedule,TrackUniform.schedule,ih (by omega),
      TrackUniform.look,TrackUniform.look,command i a y h _ _ (by omega)]

theorem prior (j : Nat) (s : Slot) (l : j≤i) :
    run (installed y P w i a) (date P w j s) (site P w j s)=stream P w j := by
  have z : site P w j s=(gate P w).tap (3*j+1)+↑(date P w j s) := by
    unfold site date TrackUniform.pin
    omega
  rw [z,command i a y h _ _ l,←z,TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]

theorem raw :
    run (row P w) (date P w i a) (here (hops P w i a))=stream P w i := by
  rw [placed i a h,TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]

theorem handoff :
    TrackChime.Courier.Port
      (source (run (installed y P w i a) (date P w i a)) (hops P w i a)) y (stream P w i) := by
  rw [←raw i a h]
  exact launched ..

end Rule30.DoubleRelay.Bobbin.Track.Post.Landing
