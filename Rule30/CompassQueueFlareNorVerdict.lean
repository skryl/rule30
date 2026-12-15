import Rule30.CompassQueueFlareNor
import Rule30.CompassQueueFlareClosed

/-! End-to-end on the moving Queue, without a prepared prefix.
A first one requires the newly promoted head to be one as well.
All other tapes are silent, including empty tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Pulse (Word)
open Rounds (waits walk)
open Center (word_bit)
open Center.Reverse (word)

abbrev Success (w : Word) := w.take 2=[true,true]

variable {w : Word} {n j : Nat}

theorem positive (h : Success w) : fuel w=0x15ec56c78 := by
  rw [fuel,cropped,h]
  decide +kernel

theorem negative (h : ¬Success w) : Rounds.shut (fuel w)=true := by
  rw [fuel,cropped]
  match w with
  | [] => decide +kernel
  | [b] => cases b <;> decide +kernel
  | b::c::u =>
    rw [show (b::c::u).take 2=[b,c] from rfl]
    cases b <;> cases c
    · decide +kernel
    · decide +kernel
    · decide +kernel
    exact False.elim (h rfl)

theorem silent (n : Nat) (h : ¬Success w) : ¬rings (board n w) :=
  Rounds.silent (rest n w).ready.armed (Rounds.initial _ _) (negative h)

theorem sent (n : Nat) (h : Success w) : first (board n w) (128+26*n) := by
  rw [show 128+26*n=11*9+11+flightTime n by unfold flightTime;omega]
  apply Rounds.alarm (rest n w).ready.armed (Rounds.initial _ _)
  rw [positive h]
  decide +kernel

theorem verdict (n : Nat) (w : Word) : rings (board n w) ↔ Success w := by
  constructor
  · exact fun g => Classical.byContradiction (fun e => silent n e g)
  exact fun h => (sent n h).rings

theorem detected (n : Nat) (w : Word) :
    rings (board n (true::w)) ↔
      (clock n (true::w)).Mark 4 1 ((clock n (true::w)).row 1) := by
  rw [verdict,(promoted n w).2.2.2]
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [Success]

def panel (j : Nat) := if j<2 then 971 else if j<8 then 715 else 203

set_option maxHeartbeats 2000000 in
private theorem checked : ∀ j : Fin 9,
    waits (fun y => walk y 10%1024==panel j.val) j.val 0x15ec56c78=true := by
  decide +kernel

theorem measured (n : Nat) (h : Success w) (l : j≤8) :
    Base (run (board n w) (11*j+10)) (site n) (47+39*10) ∧
    word (run (board n w) (11*j+10)) (site n) 10=panel j := by
  have e : waits (fun y => walk y 10%1024==panel j) j (fuel w)=true := by
    rw [positive h]
    exact checked ⟨j,by omega⟩
  obtain ⟨y,v,b,f,_⟩ := Rounds.through (rest n w).ready.armed (Rounds.initial _ _) e
  rw [beq_iff_eq] at v
  rw [run_add]
  refine ⟨(b.prefix 10 (by decide)).1,?_⟩
  rw [Rounds.packed (Rounds.path b f (by decide : 10≤11))]
  exact v

theorem driven (n : Nat) (h : Success w) (l : j≤8) :
    let a := site n
    let y := run (board n w) (11*j+10)
    Port.Pin y a ∧ y (a+8)=decide (j<2) ∧ y (a+9)=decide (j<8) := by
  let a := site n
  let y := run (board n w) (11*j+10)
  have b : Base y a (47+39*10) := (measured n h l).1
  have v : word y a 10=panel j := (measured n h l).2
  have f : ∀ k : Fin 8,(panel j).testBit k.val=bit (47+39*10+↑k.val) := by
    unfold panel
    split
    · decide +kernel
    split <;> decide +kernel
  dsimp only
  constructor
  · change Port.Pin y a
    intro i hi
    by_cases g : i<a
    · rw [b _ g]
      exact Flare.same (by omega)
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=a+↑k := ⟨(i-a).toNat,by omega⟩
    have z := f ⟨k,by omega⟩
    dsimp only at z
    rw [←word_bit y a (show k<10 by omega),v,z]
    exact Flare.same (by omega)
  change y (a+8)=_ ∧ y (a+9)=_
  rw [←show (word y a 10).testBit 8=y (a+8) from word_bit _ _ (by decide),
      ←show (word y a 10).testBit 9=y (a+9) from word_bit _ _ (by decide),v]
  by_cases e : j<2
  · rw [panel,if_pos e,decide_eq_true e,decide_eq_true (by omega : j<8)]
    decide
  rw [panel,if_neg e,decide_eq_false e]
  by_cases d : j<8
  · rw [if_pos d,decide_eq_true d]
    decide
  rw [if_neg d,decide_eq_false d]
  decide

theorem vetoed (n : Nat) (h : ¬Success w) (j : Nat) :
    let a := site n
    let y := run (board n w) (11*j+10)
    Port.Pin y a ∧ y (a+8)=true ∧ y (a+9)=true := by
  have v := Rounds.closes (rest n w).ready.armed (Rounds.initial _ _) (negative h)
  have s := (Rounds.persist v (1+11*j)).1
  rw [←run_add,show 9+(1+11*j)=11*j+10 by omega,
    show (10+(1+11*j))%11=0 by omega] at s
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [s i (by unfold site gate at *;omega)]
    exact Flare.same (by unfold site gate;omega)
  · rw [s _ (by unfold site gate;omega),
       show 18+39*↑(0:Nat)+(site n+8-gate (n+1))=16 by unfold site gate;omega]
    decide
  rw [s _ (by unfold site gate;omega),
      show 18+39*↑(0:Nat)+(site n+9-gate (n+1))=17 by unfold site gate;omega]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
