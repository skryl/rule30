import Rule30.QueueVetoApertureGeometry
import Rule30.QueueVetoApertureRun

/-! The protocol from any chosen slot and preloaded state. In
particular no new boundary, rail or driver is installed after launch. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false
open Beacon.Long (test count)

def At (x : Row) (m : Nat) (s : Trio.State) :=
  Ready x (Octet.control m) (Octet.encode (Octet.focus m) (Octet.idle m) s)

variable {x : Row} {m t : Nat} {s : Trio.State} {b : Bool}

theorem loaded (a : At x m s) :
    Ready x (Octet.tape m (Octet.control (m+1))) (Octet.encode (Octet.focus m) (Octet.idle m) s) :=
  ⟨a.base.trans (Octet.released m),a.word⟩

theorem next (a : At x m s) :
    At (run x 1048576) (m+1) (Octet.touch (Octet.mode m) (Octet.focus m) (Octet.idle m)
      s (Octet.sample x)) := by
  have v := Octet.step (Octet.live m) (loaded a)
  rwa [Octet.advance] at v

theorem sensor (a : At x m s) (dense : Bool) (l : t<1048576) :
    test count dense x t ↔ (Octet.idle m=false ∧ s=3) ∧ t=16671 :=
  Octet.detector (loaded a) (Octet.blank (loaded (next a))) dense l

def stageAt (x : Row) (m : Nat) (s : Trio.State) : Nat → Trio.State
  | 0 => s
  | n+1 => Octet.touch (Octet.mode (m+n)) (Octet.focus (m+n)) (Octet.idle (m+n))
      (stageAt x m s n) (Octet.bit x n)

theorem steps (a : At x m s) (n : Nat) :
    At (run x (1048576*n)) (m+n) (stageAt x m s n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add,stageAt]
    exact next ih

theorem detector (a : At x m s) (n : Nat) (dense : Bool) (l : t<1048576) :
    test count dense x (1048576*n+t) ↔
      (Octet.idle (m+n)=false ∧ stageAt x m s n=3) ∧ t=16671 := by
  rw [Beacon.Long.shift]
  exact sensor (steps a n) dense l

theorem held (a : At x m 3) (n : Nat) :
    At (run x (1048576*n)) (m+n) 3 := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    have p := next ih
    have e : ∀ h : Beat.Kind,∀ r : Beat.Pin,∀ d c : Bool,Octet.touch h r d 3 c=3 := by
      decide +kernel
    rwa [e] at p

theorem trigger (a : At x 136 2) (u : Prepared x b) :
    Arrives (run x 13732) b ∧ Octet.sample x=b ∧ At (run x 1048576) 137 (if b then 3 else 2) := by
  have z := loaded a
  rw [show Octet.encode (Octet.focus 136) (Octet.idle 136) 2=5 by decide] at z
  unfold Octet.tape Octet.slot at z
  have g := present z u
  have f := sample z g
  refine ⟨courier z g,f,?_⟩
  have v := next a
  rw [f] at v
  cases b <;> exact v

theorem twoSlots (a : At x 136 2) (u : Prepared x b) (dense : Bool) (l : t<2097152) :
    test count dense x t ↔ b=true ∧ t=1065247 := by
  by_cases h : t<1048576
  · rw [sensor a _ h]
    exact iff_of_false (fun v => (show (2:Trio.State)≠3 by decide) v.1.2) (by rintro ⟨_,e⟩;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Beacon.Long.shift,sensor (trigger a u).2.2 _ (by omega)]
  cases b <;> simp [show Octet.idle 137=false by decide] <;> omega

theorem alarms (a : At x 136 2) (u : Prepared x true) (n : Nat) (dense : Bool) (l : t<1048576) :
    test count dense x (1048576*(n+1)+t) ↔ Octet.idle (137+n)=false ∧ t=16671 := by
  have r : At (run x 1048576) 137 3 := (trigger a u).2.2
  rw [show 1048576*(n+1)+t=1048576+(1048576*n+t) by omega,Beacon.Long.shift,
    Beacon.Long.shift,sensor (held r n) _ l]
  simp

end Rule30.QueueVeto.Aperture
