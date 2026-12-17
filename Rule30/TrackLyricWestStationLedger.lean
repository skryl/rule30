import Rule30.TrackLyricWestStationReplay

/-! Information still present in the exterior clock. In the scan,
the deferred duration is a base-eight encoding of the actual writes.
Once the original tape has been exhausted, the current elapsed time
itself encodes the surviving line. Recovering later physical contacts
therefore does not show that the receiver needs those later bits. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1300

def inspect (k q : Nat) : Option Bool :=
  let r := q/8^k
  if r=0 then none else some (decide (r/2%2=1))

variable {p : CTS.Program} {w u z : Word} {q s k t : Nat} {c : Clock}

theorem balance (o : opening p w k t) (b : scanAt p w k q s u z) :
    t/period p=q+8^w.length*s := by
  obtain ⟨e,l,rfl,h⟩ := b
  have a := (measured o).2
  rw [e,←launch,Queue.added,Queue.limit,←Nat.mul_add,Nat.pow_mul,show (2:Nat)^3=8 by rfl,launch,←h,←l] at a
  omega

theorem suffix (l : w.length≤k) (o : opening p w k t) :
    t/period p/8^k=Queue.body (line p w k) := by
  have y := Digits.original o l
  rw [Digits.command o] at y
  exact y

theorem afterScan (l : w.length≤k) (o : opening p w k t) :
    read p k (t/period p) (sample p w k)=inspect k (t/period p) := by
  rw [genuine o,inspect,suffix l o]
  cases line p w k with
  | nil => rfl
  | cons a z =>
    cases a <;> simp [Queue.body] <;> omega

theorem committed (r : register p (trace p w) k=some c)
    (l : w.length≤k) (o : opening p w k t) :
    settle p k (sample p w k) c=.live (t/period p) := by
  have b := resolve (state r).1
  cases e : settle p k (sample p w k) c with
  | scan q s =>
    rw [e] at b
    obtain ⟨a,u,z,_,d,_⟩ := b
    rw [List.length_cons] at d
    omega
  | live q =>
    rw [e] at b
    rw [show q=t/period p from Nat.add_right_cancel (b.2.trans (measured o).2.symm)]

theorem predictable (r : register p (trace p w) k=some c)
    (l : w.length≤k) (o : opening p w k t) :
    step p k (sample p w k) c=(inspect k (t/period p)).map
      (fun a => Clock.live (Slots.increment p (t/period p) true a)) := by
  simp only [step,committed r l o,base,afterScan l o,update]

end Rule30.TrackLyric.West.Station
