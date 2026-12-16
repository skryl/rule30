import Rule30.CopperGuardMeetPlate

/-!
Exact finite exclusion up to the empty command. A checked word of
a moving row covers the shrinking part needed at the fixed receiver.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.hop Ray.walk)
open Pad (detector detects)

def mark (w n : Nat) :=
  (List.range 9).all fun i => w.testBit (n+i)==(0x1b6:Nat).testBit i

def safe : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | t+1,n,w => !(mark w n) && safe t (n-1) (Ray.hop w)

theorem detectorAt {x : Row} {n w : Nat} (h : Top x (-↑n) w) :
    detector.fires x ↔ mark w n=true := by
  rw [detects]
  have c (i : Nat) : x (0+↑i)=w.testBit (n+i) := by
    rw [show (0:Int)+↑i= -↑n+↑(n+i:Nat) by omega,h]
  simp only [Pad.alarm,mark,List.all_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨fun a i l => (c i).symm.trans (a i l).symm,fun a i l => (a i l).symm.trans (c i).symm⟩

theorem shift {x : Row} {n w : Nat} (h : Top x (-↑n) w) (t : Nat) (l : t≤n) :
    Top (run x t) (-↑(n-t:Nat)) (Ray.walk w t) := by
  intro i
  have e := h.run t i
  rw [frame,show -(n:Int)+↑i+↑t= -↑(n-t:Nat)+↑i by omega] at e
  exact e

theorem exclude {t n w : Nat} {x : Row} (h : Top x (-↑n) w)
    (a : t≤n+1) (g : safe t n w=true) : ∀ i<t, ¬detector.fires (run x i) := by
  induction t generalizing x n w with
  | zero => omega
  | succ t ih =>
    rw [safe,Bool.and_eq_true,Bool.not_eq_true'] at g
    intro i l
    cases i with
    | zero =>
      rw [run,detectorAt h,g.1]
      decide
    | succ i =>
      rw [Nat.add_comm,run_add]
      exact ih (shift h 1 (by omega)) (by omega) g.2 _ (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8500000 in
theorem tested : safe 604 604 (prior false)=true ∧ safe 445 604 (prior true)=true ∧
    mark (Ray.walk (prior false) 604) 0=true := by decide +kernel

theorem firstReport :
    detector.fires (run (start false) 604) ∧
    ∀ t<604, ¬detector.fires (run (start false) t) := by
  have e : Top (start false) (-↑(604:Nat)) (prior false) := seed false
  exact ⟨(detectorAt (shift e 604 (by decide))).mpr tested.2.2,
    exclude e (by decide : 604≤604+1) tested.1⟩

theorem never (t : Nat) : ¬detector.fires (run (start true) t) := by
  by_cases a : t<445
  · exact exclude (n:=604) (seed true) (by decide : 445≤604+1) tested.2.1 t a
  rw [show t=444+(t-444) by omega,run_add,quiet,restore,detects]
  intro f
  exact (panel.block high).1 0 _ (Pad.alarmHit f)

end Rule30.Copper.GuardMeet
