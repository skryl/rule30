import Rule30.FlareTrackBeatChannel
import Rule30.CompassQueueFlareRounds

/-! On an autonomous row the packet occurs exactly at ticks 125, 257 and 362 through the first catch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false
variable {x : Row} {m t i : Nat}

open Fast (Top)

def board (m y : Nat) : Row := fun j =>
  if j<station m then bit (132+(j-station m)) else y.testBit (j-station m).toNat

theorem init (m y : Nat) : installed (board m y) m :=
  fun _ h => if_pos h

theorem upper (m y : Nat) : Top (board m y) (station m) y := by
  intro i
  rw [board,if_neg (by omega),show (station m+↑i-station m).toNat=i by omega]

def edge (t : Nat) : Bool := (0x3df:Nat).testBit (t%11)

private theorem edgeBit (t : Nat) : edge t=bit (132+39*↑t-1) := by
  have e : ∀r : Fin 11,(0x3df:Nat).testBit r.val=bit (132+39*↑r.val-1) := by decide +kernel
  exact (e ⟨t%11,by omega⟩).trans (same (by dsimp;omega))

def walk (y : Nat) : Nat → Nat
  | 0 => y
  | t+1 => Watched.tick (edge t) (walk y t)

theorem upperStep {y : Nat} (b : Base x (station m) (132+39*↑t))
    (h : Top x (station m) y) :
    Top (Rule30.step x) (station m) (Watched.tick (edge t) y) := by
  intro i
  cases i with
  | zero =>
    rw [Rule30.step,Watched.tick_zero,Int.natCast_zero,Int.add_zero,
      b _ (by omega),show 132+39*↑t+(station m-1-station m)=132+39*↑t-1 by omega,
      edgeBit,show x (station m)=y.testBit 0 from (by simpa using h 0),
      show x (station m+1)=y.testBit 1 by simpa using h 1]
  | succ i =>
    rw [Rule30.step,Watched.tick_next,show station m+↑(i+1:Nat)-1=station m+↑i by omega,
      show station m+↑(i+1:Nat)+1=station m+↑(i+2:Nat) by omega,h i,h (i+1),h (i+2)]

theorem replay (y : Nat) (b : ∀i<t,clear (board m y) m i) :
    Top (run (board m y) t) (station m) (walk y t) := by
  induction t with
  | zero => exact upper _ _
  | succ t ih =>
    have g : ∀i<t,clear (board m y) m i := fun i hi => b i (by omega)
    exact upperStep (waiting (init _ _) g) (ih g)

def dates (t : Nat) := t=125 ∨ t=257 ∨ t=362
instance (t : Nat) : Decidable (dates t) := by unfold dates;infer_instance

def sample (t y : Nat) :=
  (y%128=0x5e ↔ dates t) ∧ (t%11=5 → y.testBit 0=false) ∧
  (t%11=10 → t<362 → y.testBit 0=true)
instance (t y : Nat) : Decidable (sample t y) := by unfold sample;infer_instance

def verify : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,y => decide (sample t y) && verify n (t+1) (Watched.tick (edge t) y)

def seed := 0x38fc6

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem trace : verify 363 0 seed=true := by decide +kernel

private theorem verified {t n : Nat} (h : verify n t (walk seed t)=true)
    (b : t≤i) (g : i<t+n) : sample i (walk seed i) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : i=t
    · rw [e];exact h.1
    exact ih (t:=t+1) h.2 (by omega) (by omega)

theorem checked (b : t≤362) : sample t (walk seed t) :=
  verified (t:=0) (n:=363) trace (by omega) (by omega)

theorem clean (m : Nat) (b : t<362) : clear (board m seed) m t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have g := replay (t:=t) (m:=m) seed (fun j hj => ih j hj (by omega))
    have q := checked (t:=t) (by omega)
    have f := g 0
    rw [Int.natCast_zero,Int.add_zero] at f
    exact ⟨fun e => f.trans (q.2.1 e),fun e => f.trans (q.2.2 e b)⟩

theorem actual (m : Nat) (b : t≤362) : packet (board m seed) m t ↔ dates t := by
  have g := replay (t:=t) (m:=m) seed (fun _ e => clean m (by omega))
  rw [packet,Rounds.packed g]
  exact (checked b).1

theorem caughtAt (m : Nat) :
    Column.initialPair (board m seed) (544+286*m) ∧ Column.Heartbeat.breaks (board m seed) (545+286*m) :=
  detected ((actual m (t:=362) (by decide)).mpr (.inr (.inr rfl))) (by decide) (init m seed)
    (fun _ e => clean m e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
