import Rule30.DoubleRelayBobbinTrackRetryWallFlight

/-! Change one emitted bit. Earlier sampling dates and both comparison
dates at this ray are unchanged. The receiver still finds a discrepancy
but now receives the opposite value. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (n : Nat) (c : Channel)
local notation "D" => Queue.Diagonal.date p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "S" => Rail.Seek.memory p F
local notation "U" => visit p (run X)
local notation "I" => index (3*n) c
local notation "K" => D I
local notation "E" => Sparse.emission p w n c

def changed : World := fun t =>
  if t<E then run X t else run (Rail.edit p w n c) (t-E)

local notation "Y" => changed p w n c

theorem single (i : Int) :
    Y E i≠run X E i ↔ i=Sparse.site p w n c := by
  rw [changed,if_neg (Nat.lt_irrefl E),Nat.sub_self]
  exact Rail.single ..

theorem ahead {k : Nat} (l : k<K) (t : Nat) :
    ray Y k t=ray (run X) k t := by
  rw [ray,ray,changed]
  split
  · rfl
  next h =>
    have g := Rail.phase p w n c (t-E)
    have u := ((Rail.front p w n c).after (t-E)).2 ((↑t:Int)-↑k) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : E≤t)] at u

theorem flip {t : Nat} (l : E≤t) : ray Y K t=(!ray (run X) K t) := by
  have q := (Rail.front p w n c).after (t-E)
  have g : Sparse.site p w n c+↑(t-E:Nat)=(↑t:Int)-↑K := by
    have := Rail.phase p w n c (t-E)
    omega
  have b := q.1
  rw [g,←run_add,Nat.add_sub_of_le l] at b
  rw [ray,ray,changed,if_neg (Nat.not_lt_of_ge l)]
  exact Bool.eq_not_of_ne b

theorem untouched {k : Nat} (l : k≤K) : visit p Y k=U k := by
  apply prior
  intro i a
  have b := Nat.lt_of_lt_of_le a l
  exact ⟨ahead p w n c b _,ahead p w n c b _⟩

theorem opposite (l : w.length≤n) (valid : c=.head ∨ c=.late) :
    readout p (visit p Y K) (ray Y K)=
      some (!(F (Rail.Double.time p Rail.Double.simple n
        (Rail.Double.reg p Rail.Double.simple F n) c))) := by
  have z : readout p (U K) (ray (run X) K)=
      some (F (Rail.Double.time p Rail.Double.simple n (Rail.Double.reg p Rail.Double.simple F n) c)) := by
    rw [contact_eq p w _ (by rw [projected];exact seeking p w _),projected]
    exact Rail.Seek.detected p w n c valid
  have h := gap p w n c l valid
  have g := (between p (run X) K).2.1
  rw [untouched p w n c (Nat.le_refl _),readout,flip p w n c (Nat.le_of_lt h),
    flip p w n c (Nat.le_of_lt (Nat.lt_trans h g))]
  rw [readout] at z
  split at z
  · contradiction
  next y =>
    rw [if_neg (fun e => y (Bool.not_inj e))]
    exact congrArg (fun b => some (!b)) (Option.some.inj z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
