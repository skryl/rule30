import Rule30.CompassRibbon

/-!
Two 18-site launchers read the next raw cell. Both work for every
continuation beyond that cell. The earlier pulse can represent the
input or its complement. Both choices share exactly the same timing.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Cargo
open Ruler

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

dispatchCutCertificate directOff 19585029781 3112009607625113 0 1 0 39 26 80 26 0 1 0 60 16
dispatchCutCertificate directOn 308766768339473869 13052714345300444460441 0 1 0 59 37 80 37 0 1 0 60 16
dispatchCutCertificate invertOn 142133582126765517 13052714345300444460441 0 1 0 59 37 80 37 0 1 0 60 16
dispatchCutCertificate invertOff 410427053717 3112009607625113 0 1 0 39 26 80 26 0 1 0 60 16

def code (a : Bool) := if a then 75489 else 38625

def patch (a : Bool) (j : Int) : Bool :=
  if j<32 then stock 0 j else stock 0 j ^^ (code a).testBit (j-32).toNat

def send (a : Bool) (y : Row) : Row := fun j => if j<50 then patch a j else y j

def start (b : Bool) : Int := if b then -8 else 12
def time (b : Bool) := if b then 37 else 26
def length (b : Bool) := if b then 59 else 39
def exitWidth (a b : Bool) := if a && !b then 5 else 7

private def init (a b : Bool) := if a then
    if b then invertOn_word else invertOff_word
  else if b then directOn_word else directOff_word
private def drive (b : Bool) := if b then directOn_drive else directOff_drive

private theorem route (a b : Bool) :
    Route Form.right.group Form.right.group (length b) (exitWidth a b)
      (init a b) (drive b) (time b) := by
  cases a <;> cases b
  · exact directOff
  · exact directOn
  · exact invertOff
  · exact invertOn

private theorem first (a b : Bool) (i : Fin (length b)) :
    (init a b).testBit i.val=
      if start b+↑i.val<50 then patch a (start b+i.val) else a ^^ b := by
  cases a <;> cases b <;> decide +revert +kernel

private theorem leads (b : Bool) (t : Fin (time b)) (i : Fin 2) :
    (drive b).testBit (2*t.val+i.val)=stock t.val (start b+i.val) := by
  cases b <;> decide +revert +kernel

private theorem positions (a b : Bool) :
    start b<32 ∧ start b+↑(length b)=51 ∧ 5≤exitWidth a b ∧
    LowEq (evolve (init a b) (time b)) 17 5 ∧ Aligned .right (time b) (start b) := by
  cases a <;> cases b <;> unfold Aligned <;> decide +kernel

variable {x : Row} {a b : Bool}

private theorem install (h : x 50=(a ^^ b)) :
    Mark Form.right.group (length b) (init a b) (send a x) (start b) := by
  refine ⟨?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  intro i hi
  have u := (positions a b).2.1
  rw [send,first a b ⟨i,hi⟩]
  simp only
  split
  · rfl
  rw [show start b+↑i=50 by omega,h]

theorem launch (h : x 50=(a ^^ b)) :
    Lane .right (frame (send a x) (time b)) (time b) (start b) ∧
    Clean (send a x) 0 (time b) (start b) := by
  obtain ⟨last,trace⟩ := route a b _ _ (install h)
  have pos := positions a b
  have edge (t : Nat) (lt : t<time b) (i : Nat) (lo : i<2) :
      frame (send a x) t (start b+i)=stock t (start b+i) := by
    rw [trace _ lt _ lo,Nat.testBit_shiftRight]
    exact leads b ⟨t,lt⟩ ⟨i,lo⟩
  have lower (t : Nat) (le : t≤time b) (j : Int) (lo : j<start b) :
      frame (send a x) t j=stock t j := by
    induction t generalizing j with
    | zero =>
      have f := pos.1
      rw [origin,send,if_pos (by omega),patch,if_pos (by omega)]
    | succ t ih =>
      have prev (k : Int) (hk : k<start b+2) :
          frame (send a x) t k=stock t k := by
        by_cases low : k<start b
        · exact ih (by omega) _ low
        have d := edge t (by omega) (k-start b).toNat (by omega)
        rwa [show start b+↑(k-start b).toNat=k by omega] at d
      rw [add,tick,prev _ (by omega),prev _ (by omega),prev _ (by omega),stock.next]
  constructor
  · refine ⟨pos.2.2.2.2,⟨fun i hi => ?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,fun j lo => ?_⟩
    · change i<5 at hi
      exact (last.1 _ (Nat.lt_of_lt_of_le hi pos.2.2.1)).trans (pos.2.2.2.1.read _ hi)
    simp [lower _ (Nat.le_refl _) j lo]
  intro t lt j lo
  rw [Nat.zero_add]
  by_cases low : j<start b
  · exact lower _ (by omega) j low
  have d := edge t lt (j-start b).toNat (by omega)
  rwa [show start b+↑(j-start b).toNat=j by omega] at d

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Cargo
