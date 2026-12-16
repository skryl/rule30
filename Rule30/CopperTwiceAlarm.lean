import Rule30.CopperTwicePast

/-! The same stationary receiver as in the padded example. On the
positive branch the only report up to 72 ticks after contact is at
the end. A diagnostic copy with the contact restored high gives no
report during that interval. The quiet branch is silent forever. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open Pad (detector alarm detects)

def sample (w t : Nat) := ∀ i : Fin 9,
  (Ray.walk w t).testBit (72-t+i.val)=(0x1b6:Nat).testBit i.val
def vetoBits := strip true ^^^ 2^103

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6500000 in
private theorem bursts : ∀ i : Fin 73,
    (sample (strip true) i.val ↔ i.val=72) ∧ ¬sample vetoBits i.val := by
  unfold sample
  decide +kernel

theorem reads {x : Row} {w t : Nat} (h : Top x (-72) w) (l : t≤72) :
    alarm (run x t) ↔ sample w t := by
  have c (i : Nat) :
      run x t (0+↑i)=(Ray.walk w t).testBit (72-t+i) := by
    have e := h.run t (72-t+i)
    rw [frame,show (-72:Int)+↑(72-t+i:Nat)+↑t=0+↑i by omega] at e
    exact e
  constructor
  · exact fun a i => (c _).symm.trans (a _ i.isLt).symm
  exact fun a i l => (a ⟨i,l⟩).symm.trans (c _).symm

def report (n : Nat) := date n+72
def edit (n : Nat) := Tower.trial (run (start n true) (date n)) 31 true
variable (n : Nat)

theorem quietAll (t : Nat) : ¬detector.fires (run (start n false) t) := by
  rw [detects]
  by_cases h : t≤date n
  · exact noEarly n false t h
  rw [show t=date n+(t-date n) by omega,run_add,quiet,restored]
  intro a
  exact (prepared.block high).1 0 _ (Pad.alarmHit a)

theorem activeWindow (t : Nat) (h : t≤72) :
    detector.fires (run (start n true) (date n+t)) ↔ t=72 := by
  rw [detects,run_add,reads (aperture n true) h]
  exact (bursts ⟨t,by omega⟩).1

theorem firstReport :
    detector.fires (run (start n true) (report n)) ∧
    ∀ t<report n, ¬detector.fires (run (start n true) t) := by
  refine ⟨(activeWindow n 72 (by decide)).mpr rfl,?_⟩
  intro t l
  unfold report at l
  by_cases h : t≤date n
  · rw [detects];exact noEarly n true t h
  rw [show t=date n+(t-date n) by omega,activeWindow n _ (by omega)]
  omega

theorem veto (t : Nat) (l : t≤72) : ¬detector.fires (run (edit n) t) := by
  have u : Top (edit n) (-72) vetoBits := by
    intro i
    rw [edit,Tower.trial,vetoBits,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=103
    · rw [e,if_pos (by decide)];decide +kernel
    rw [if_neg (by omega),aperture,decide_eq_false (show ¬103=i by omega),Bool.xor_false]
  rw [detects,reads u l]
  exact (bursts ⟨t,by omega⟩).2

theorem detected (b : Bool) : detector.eventually (start n b) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨t,f⟩ => quietAll n t f) Bool.false_ne_true
  exact iff_of_true ⟨_,(firstReport n).1⟩ rfl

end Rule30.Copper.Twice
