import Rule30.TrackStackCommit

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)
open TrackNext (packet)

abbrev Bits := Nat → Bool

def Channel (u : Word) (p : Bits) :=
  ∀a,0<a → ∃m,TrackNext.Send u a (2*a) m ∧ m.high=p a

def tape (u : Word) (t : Nat) := (packet u (epoch u+t)).high

variable {u : Word} (h : u≠[]) {p : Bits}

include h in
theorem existsChannel : ∃p,Channel u p :=
  ⟨fun a => (packet u a).high,fun _ w => ⟨_,(TrackNext.receipt h w).mpr ⟨rfl,rfl⟩,rfl⟩⟩

include h in
theorem transfer (g : Channel u p) (a : Nat) (w : 0<a) : p a=(packet u a).high := by
  obtain ⟨m,v,e⟩ := g a w
  rw [←e,((TrackNext.receipt h w).mp v).2]

include h in
theorem view (g : Channel u p) : (fun t => p (epoch u+t))=tape u :=
  funext fun t => transfer h g _ (TrackRay.age u t)

include h in
theorem fold (g : Channel u p) (j m : Nat) :
    p (2^j*(2*m+1))=decide (m%2=1) := by
  have w := Nat.mul_pos (Nat.two_pow_pos j) (show 0<2*m+1 by omega)
  rw [transfer h g _ w,TrackNext.packet,TrackNative.rank (location j m)]
  cases m with
  | zero => simp
  | succ m =>
    have z : 2^j*(2*(m+1)+1)≠2^j := by
      have v := Nat.mul_lt_mul_of_pos_left (show 1<2*(m+1)+1 by omega) (Nat.two_pow_pos j)
      rw [Nat.mul_one] at v;omega
    rw [if_neg z]
    change TrackNext.read _ _ _=_
    have y : 2^j*(2*(m+1)+1)=3*2^j+2^(j+1)*m := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 3,←Nat.mul_add];congr 1;omega
    rw [TrackNext.read,TrackNext.folded,TrackNext.folded,y,Nat.add_right_comm
      (3*2^j) (2^(j+1)*m),TrackNext.shift]
    cases v : TrackNext.ray u (3*2^j+TrackNative.delay (TrackStripe.depth u (j+1))) j <;>
      by_cases l : m%2=1 <;> simp [l] <;> omega

end Rule30.TrackStack
