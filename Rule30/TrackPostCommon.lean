import Rule30.TrackPostArm

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

def cell (u : Word) (t d : Nat) := run (input u) t (origin u t-↑d)

variable {u v : Word} (h : u≠[]) (g : v≠[])

theorem nextCell (u : Word) (t d : Nat) :
    cell u (t+1) (d+2)=
      (cell u t (d+2) ^^ (cell u t (d+1) || cell u t d)) := by
  rw [cell,cell,cell,cell,run,step,localRule,
    show origin u (t+1)-↑(d+2:Nat)-1=origin u t-↑(d+2:Nat) by unfold origin;omega,
    show origin u (t+1)-↑(d+2:Nat)+1=origin u t-↑d by unfold origin;omega,
    show origin u (t+1)-↑(d+2:Nat)=origin u t-↑(d+1:Nat) by unfold origin;omega]

include h g in
theorem same (t d : Nat) : cell u t d=cell v t d := by
  induction t generalizing d with
  | zero =>
    rw [cell,cell,run,run,origin,origin,Int.natCast_zero,Int.add_zero,Int.add_zero]
    cases d with
    | zero => rw [Int.natCast_zero,Int.sub_zero,Int.sub_zero,TrackStripe.beginAt,
        TrackStripe.beginAt]
    | succ d =>
      rw [TrackStripe.blank u _ (.inl (by omega)),TrackStripe.blank v _ (.inl (by omega))]
  | succ t ih =>
    match d with
    | 0 =>
      rw [cell,cell,Int.natCast_zero,Int.sub_zero,Int.sub_zero,
        (TrackStripe.oscillator h _).2.2,(TrackStripe.oscillator g _).2.2]
    | 1 =>
      rw [cell,cell,Int.natCast_one,
        (TrackStripe.oscillator h _).2.1,(TrackStripe.oscillator g _).2.1]
    | d+2 => rw [nextCell,nextCell,ih d,ih (d+1),ih (d+2)]

include h g in
theorem fixedDepth (j : Nat) : depth u j=depth v j := by
  have x := scan h (2^j) (Nat.two_pow_pos _)
  have y := scan g (2^j) (Nat.two_pow_pos _)
  rw [levelAt] at x y
  have f : raw u (2^j)=raw v (2^j) := by
    funext d
    rw [raw,raw,
      show origin u (2^j)-↑d+↑(delay d)=origin u (2^j+delay d)-↑d by unfold origin;omega,
      show origin v (2^j)-↑d+↑(delay d)=origin v (2^j+delay d)-↑d by unfold origin;omega]
    exact same h g _ _
  unfold EndAt at x;rw [f] at x
  exact x.unique y

include h g in
theorem fixedRay (t j : Nat) : ray u t j=ray v t j := by
  rw [TrackNext.ray,TrackNext.ray,TrackNext.site,TrackNext.site,fixedDepth h g,
    show edge u-↑(depth v (j+1))+↑t=origin u t-↑(depth v (j+1)) by unfold origin;omega,
    show edge v-↑(depth v (j+1))+↑t=origin v t-↑(depth v (j+1)) by unfold origin;omega]
  exact same h g _ _

end Rule30.TrackPost
