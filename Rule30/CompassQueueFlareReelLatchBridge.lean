import Rule30.CompassQueueFlareReelLatchResult

/-! Reel Full and Reel Serial have the same stationary continuation whenever precisely two pairs survive. Low contacts retain the Reel Full schedule. Controlled high contacts use the latch strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}

variable {v : Word}

def serialStart (n : Nat) := 4+52*width n
def fullStart (n : Nat) := serialStart n+4*n+2

theorem serial_time (n : Nat) : start (serialStart n)=instant n (4*n) := by
  rw [last];unfold start serialStart due date;omega

theorem full_time (n : Nat) : start (fullStart n)=Full.tick n (4*n+2) := by
  rw [Full.tick,if_neg (by omega)]
  unfold start fullStart serialStart due date;omega

theorem full_pool (h : Full.running v) : Pool (run (Full.code.row v)) := by
  rw [Full.encoded];exact fun t _ l => Full.protected_region h t l

theorem serial_pool (h : true ∈ v) : Pool (Serial.trajectory v) :=
  fun t _ l => Serial.west h t l

theorem full_bridge (h : Full.running v) (e : Full.tally v=2) (i : Nat) :
    let f := run (Full.code.row v)
    let d := fullStart v.length + 2*i
    let j := 4*v.length+2+2*i
    start d=Full.tick v.length j ∧ early d=Full.tick v.length (j+1) - 11 ∧
    decode (f (start d))=Full.atStep v j ∧ decode (f (early d))=Full.atStep v (j+1) := by
  dsimp only
  have a : start (fullStart v.length+2*i)=Full.tick v.length (4*v.length+2+2*i) := by
    rw [Full.tick,if_neg (by omega)]
    unfold start fullStart serialStart due date;omega
  refine ⟨a,?_,?_,?_⟩
  · rw [early,a,Full.tick,if_neg (by omega),Full.tick,if_neg (by omega)]
    omega
  · rw [((full_pool h).low _).1,Full.late_state h (by omega),Full.loop,if_pos (by omega),e];rfl
  rw [((full_pool h).high _).1,Full.late_state h (by omega),Full.loop,if_neg (by omega),e];rfl

theorem serial_bridge (e : v.count true=2) (i : Nat) :
    let f := Serial.trajectory v
    let d := serialStart v.length+2*i
    let j := 4*v.length+2*i
    decode (f (start d))=Serial.inspect v j ∧ decode (f (early d))=Serial.inspect v (j+1) := by
  dsimp only
  have h : true ∈ v := List.count_pos_iff.mp (by omega)
  have p : 0<v.length := by have a : v.count true≤v.length := List.count_le_length;omega
  have a := serial_pool h
  rw [(a.low _).1,(a.high _).1,Serial.final p (.inr h) (by omega),Serial.final p (.inr h) (by omega),
    show 4*v.length+2*i=2*(2*v.length+i) by omega,even (.inr h),odd (.inr h),
    final (by omega),stable (by omega),e]
  exact ⟨rfl,rfl⟩

theorem ordinary (h : Full.running v) (e : Full.tally v=2) (m k : Nat) :
    let f := run (Full.code.row v)
    let d := fullStart v.length
    let y := path f d m k
    (∀i,decode (f (start (d+2*i)))=Full.atStep v (4*v.length+2+2*i)) ∧
    First (fun j => CTS.halted (inspect y (start d) j)) (2*rounds m k) ∧
    First (double (beat y)) (start d+22*rounds m k) := by
  have u := (full_pool h).result (fullStart v.length) m k
  exact ⟨fun i => (full_bridge h e i).2.2.1,u.2.2.1,u.2.2.2.1⟩

theorem serial (e : v.count true=2) (m k : Nat) :
    let f := Serial.trajectory v
    let d := serialStart v.length
    let y := path f d m k
    (∀i,decode (f (start (d+2*i)))=Serial.inspect v (4*v.length+2*i)) ∧
    First (fun j => CTS.halted (inspect y (start d) j)) (2*rounds m k) ∧
    First (double (beat y)) (start d+22*rounds m k) := by
  have h : true ∈ v := List.count_pos_iff.mp (by omega)
  have u := (serial_pool h).result (serialStart v.length) m k
  exact ⟨fun i => (serial_bridge e i).1,u.2.2.1,u.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
