import Rule30.DoubleRelayBobbinTrackPostClashRead
import Rule30.DoubleRelayBobbinTrackPostClashForce

/-! A periodic western half would keep the previous station's
trace indefinitely, contradicting a second flight. The same
obstruction holds for just two consecutive columns. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Birch (Exterior)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackChime.Courier
set_option Elab.async false

theorem size {P w : Word} {H : Prop} (h : Latch.Emitter P w H)
    (a : Resume.Board P w) (i : Nat) : 20002≤(Resume.pin a.clock P w i-164).toNat := by
  have l := (Resume.interval a.clock h i).1
  have u : 2147483648≤Resume.group a.clock i :=
    Nat.le_trans (TrackChime.Cycle.large ..) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have f := Resume.gap_le a.clock i
  unfold Resume.gap at f
  rw [Resume.pin,Clock.tap,show a.clock.d=38 from rfl]
  omega

variable {x y z : Row} {d : Int} {E s k L R a p : Nat} {b b' u : Bool}

/-- Quantitative bound for a frozen first station and a new flight.
The periodic challenger may use arbitrary initial data everywhere
east of its tail. The only observations compared are columns d,d+1. -/
theorem fastPrice (old : Sink.Launch (run x E) 0 b)
    (g : Mask.Pin (Post.source (run y s) k) (Mask.control k) u b')
    (l : 20002≤k) (lt : E+482≤s)
    (fixed : ∀j : Int,-↑L≤j → x j=y j)
    (m : L≤884+s+145760) (len : d-↑R≤ -884-↑(s+145760:Nat))
    (agree : Pair y z d R) (ext : Exterior z a p) (pos : 0<p) :
    L<a+p+2*(E+482+17036)+1+d.natAbs := by
  by_cases f : L<a+p+2*(E+482+17036)+1+d.natAbs
  · exact f
  exfalso
  have back := TrackChime.Cycle.active (Sink.landed old)
  rw [show Sink.arrival 0=482 from rfl,←run_add] at back
  have eq : ∀j : Int,j≤d → x j=z j := by
    apply force (L:=L) (determined back) ext pos (by omega) (by omega)
    intro j q r
    exact (fixed j q).trans (previous agree j (by omega) r)
  obtain ⟨t,v,e⟩ := tight old g l lt
  apply e
  apply light_cone
  intro j q r
  by_cases w : -↑L≤j
  · exact fixed _ w
  exact (eq j (by omega)).trans (previous agree j (by omega) (by omega)).symm

theorem price (old : Sink.Launch (run x E) 0 b)
    (g : Mask.Pin (Post.source (run y s) k) (Mask.control k) u b')
    (l : 20002≤k) (lt : E+482≤s)
    (fixed : ∀j : Int,-↑L≤j → x j=y j)
    (_m : L≤884+s+64360*k) (len : d-↑R≤ -884-↑(s+64360*k:Nat))
    (agree : Pair y z d R) (ext : Exterior z a p) (pos : 0<p) :
    L<a+p+2*(E+482+17036)+1+d.natAbs := by
  by_cases f : L≤884+s+145760
  · exact fastPrice old g l lt fixed f (by omega) agree ext pos
  obtain ⟨t,v,e⟩ := tight old g l lt
  exact False.elim (e (light_cone (fun j a _ => fixed j (by omega))))

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
