import Rule30.TrackPostMatch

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
open TrackRay (command)

def age (P : CTS.Program) (u : Word) (k : Nat) :=
  launch (3*k) (command P u k)

def post (P : CTS.Program) (u : Word) (k : Nat) :=
  (col u (age P u k)).toNat

variable {P : CTS.Program} {u : Word} {k : Nat}

theorem opening (w : 0<k) : body u+2≤age P u k := by
  have y := TrackRay.extend (CTS.initial P u) 0 k
  rw [Nat.zero_add] at y
  change epoch u+k≤age P u k at y
  rw [TrackStripe.formula] at y;omega

theorem position (w : 0<k) : ↑(post P u k)=col u (age P u k) := by
  have y := opening (u:=u) (P:=P) w;unfold post col edge;omega

theorem date (w : 0<k) : age P u k=post P u k+body u+2 := by
  have y := position (u:=u) (P:=P) w;unfold col edge at y;omega

theorem armAt (w : 0<k) :
    Arm (input u) (post P u k) (age P u k) := by
  have y := date (u:=u) (P:=P) w
  have z := TrackStripe.even u;unfold edge at z
  have v : 2∣age P u k :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (show 2^1%2=0 by decide))
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤3*k by omega)) (Queue.aligned ..))
  exact (arm ..).mpr ⟨by omega,y⟩

theorem ageStep (P : CTS.Program) (u : Word) (k : Nat) :
    age P u k+2^(3*k)≤age P u (k+1) := by
  let z := CTS.initial P u
  have e : iterateSource CTS.next z (k+1)=CTS.next (iterateSource CTS.next z k) := by
    generalize z=y
    induction k generalizing y with
    | zero => rfl
    | succ k ih => exact ih (CTS.next y)
  unfold age command;rw [Nat.mul_succ,e]
  exact TrackRay.growth _ _

theorem spacing (w : 0<k) :
    post P u k+2^(3*k)≤post P u (k+1) := by
  have d := ageStep P u k
  rw [date w,date (show 0<k+1 by omega)] at d;omega

end Rule30.TrackPost
