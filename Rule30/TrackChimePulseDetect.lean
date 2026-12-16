import Rule30.TrackChimePulseRoute

/-! Any selected copy on the 35-tick grid works, including for the
online timing update. Omitting earlier observations does not change
the Rule 30 orbit. This is still an external selection of columns. -/
namespace Rule30.TrackChime.Pulse
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open ForwardLoom.Spur
open Walker (Hands)
open Cycle (Board)
open Beat (Routed)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {P w : Word} {H : Prop} {n : Nat} (a : Board P w) (m : Nat) (κ : Nat → Nat)

def retryLook (i : Nat) (v : Hands) :=
  let t := due P w i v*scale m
  broken a.x (t+146800640+35*κ i) (column t (ray a m i) 146800640+↑(35*κ i:Nat))

def retrySchedule : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := retrySchedule i
    Walker.advance (Latch.table P) i v (retryLook a m κ i v)

def retryTime (i : Nat) := due P w i (retrySchedule a m κ i)*scale m+146800640+35*κ i
def retryBit (i : Nat) := retryLook a m κ i (retrySchedule a m κ i)
def received (t : Nat) := ∃i,retryBit a m κ i=true ∧ retryTime a m κ i=t

variable (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m)
    (p : ∀i,safe a m i (35*κ i))
include h g l p

theorem synced (i : Nat) : retrySchedule a m κ i=schedule a m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [retrySchedule,schedule]
    rw [ih]
    have v : retryLook a m κ i (schedule a m i)=look a m i (schedule a m i) :=
      (train a m h g l i _ (p i)).trans (read a m h g l i).symm
    rw [v]

theorem recovered (i : Nat) : retryBit a m κ i=TrackTriplet.samples P w i := by
  rw [retryBit,synced a m κ h g l p]
  exact train a m h g l i _ (p i)

theorem timed (i : Nat) : retryTime a m κ i=cross a m i+35*κ i := by
  rw [retryTime,synced a m κ h g l p]
  rfl

theorem matching :
    ∃f,Routed (TrackTriplet.pulses P w (adjust w)) (received a m κ) f := by
  classical
  let start := TrackTriplet.arrival P w (adjust w)
  let b := retryTime a m κ
  let f := fun t => if r : ∃i,start i=t then b (Classical.choose r) else 0
  have unique (i j : Nat) (r : start i=start j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : start i<start j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : start j<start i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (start i)=b i := by
    have r : ∃k,start k=start i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ e
    rw [act i,act j]
    have z := (ordered a m h g l (TrackTriplet.reflects e) _ (p i)).1
    unfold b
    rw [timed a m κ h g l p,timed a m κ h g l p]
    omega
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    unfold b
    rw [timed a m κ h g l p]
    have := phase a m h g l i
    omega
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [recovered a m κ h g l p] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [recovered a m κ h g l p];exact v,(act i).symm⟩

theorem detect : TrackChime.Trio.locked (received a m κ) ↔ H := by
  obtain ⟨_,r⟩ := matching a m κ h g l p
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

omit h g l p in
theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (c : ∀i,35*κ i≤2000000+3*i) :
    TrackChime.Trio.locked
        (received (Octet.board Latch.Script.P (Latch.Script.word q s)) 12500000 κ) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply detect _ _ _ (Latch.Script.correct q s) (Octet.liveBoard _ _)
  · change 38+147849216≤12*12500000
    decide
  intro i
  change 38+147849216+35*κ i≤3*i+1+12*12500000
  have := c i
  omega

end Rule30.TrackChime.Pulse
