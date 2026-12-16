import Rule30.PentaReedSignal
import Rule30.PentaMatchBoot

/-! A shared appointment for opposite generated bits. A date-only
function cannot select the next step on these two valid launches. -/
namespace Rule30.Penta.Reed.Match
open Penta.Match (q input stepSize taps born initial halts)
open Penta.Match.Boot (fitted masks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 1200000

local notation "P" => Penta.Match.program
local notation "board" => Penta.Match.Boot.raw
def appointment := 9298284507
def next (b : Bool) := if b then 10641522651 else 10640465883

private theorem encoded (b : Bool) (M : Veil.Key) (h : M 3=b) :
    Veil.face 2 3 M [b]=3547 := by
  change 3+8*(3+8*(7+8*((if b=M 3 then 6 else 4)+8*0)))=3547
  rw [h,if_pos rfl]

private def Z : Veil.Key := fun _ => false

private theorem layout : Veil.cursor 3547=3 ∧ Veil.width 3547=4 ∧ Veil.origin 3547=2 :=
  Veil.parse 2 3 Z [false] (by decide)

private theorem arrived : pack P 3547 0=appointment := by
  rw [pack,residue,if_pos rfl,shifted,layout.1,layout.2.1]
  decide +kernel

theorem shared (b : Bool) :
    walk P q (board b) 7=appointment := by
  have h : line P (input b) 3=[b] := (born b).2.1
  have u : count P (input b) 3=7 := by rw [count,h];rfl
  have z := run_at P q (input b) (by simp [Penta.Match.input]) 3
    (Veil.earlier_live P (input b) 3 (by rw [h];simp))
  rw [u,h,fitted] at z
  have g : walk P q (board b) 7=pack P (Veil.face 2 3 (Penta.Match.Boot.key b) [b]) 0 := z.1
  rw [g,encoded b _ (masks b 3),arrived]

theorem choice (b : Bool) :
    cell P q (board b) appointment=b := by
  have h : line P (input b) 3=[b] := (born b).2.1
  have u : count P (input b) 3=7 := by rw [count,h];rfl
  have z := reads P q (input b) 3 (by rw [h];simp)
  rw [u,h] at z
  rw [←shared b]
  exact z

theorem bit (b : Bool) : run (board b) 297545104224 297545104185=b := by
  have g := choice b
  have h : q.tap (address P appointment)= -39 := by
    have v : Clean (Veil.width 3547+1) (residue 3547 0) :=
      clean 2 3 0 Z [false] (by decide) (by simp)
    have c := decode P v (positive P)
    rw [arrived] at c
    rw [address,if_neg (by decide : appointment%8≠0),c.2,if_pos rfl,c.1,layout.1]
    exact taps 3
  rw [Reed.raw,stepSize,h] at g
  exact g

private theorem tailLayout :
    Veil.cursor 4059=4 ∧ Veil.width 4059=4 ∧ Veil.origin 4059=2 :=
  Veil.parse 2 4 Z [] (by decide)

private theorem newPack (b : Bool) :
    pack P 4059 (Veil.issue P 3 b).length=next b := by
  rw [pack,residue,shifted,tailLayout.1,tailLayout.2.1,tailLayout.2.2]
  cases b <;> decide +kernel

theorem next_step (b : Bool) : step P appointment b=next b := by
  have f : step P (pack P 3547 0) b=update P 3547 0 b :=
    change_mode P (M:=Z) (w:=[false]) (m:=2) (k:=3)
      (by decide) (by decide) (positive P) (by simp) b
  rw [arrived] at f
  rw [f,update,if_pos rfl,Veil.front,layout.1,←newPack]
  rfl

theorem late (b : Bool) : walk P q (board b) 8=next b := by
  rw [show 8=7+1 by rfl,walk,shared]
  change step P appointment (cell P q (board b) appointment)=_
  rw [choice,next_step]

theorem exact (b : Bool) :
    alarm (walk P q (board b) 8)=true ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [late,halts,alarm_ok,←newPack]
  have g : Veil.face 2 4 Z []=4059 := rfl
  rw [←g,final_iff P (by decide) (by decide)]
  cases b <;> decide

theorem distinct (f : Nat → Nat) :
    ¬∀ b,f (walk P q (board b) 7)=walk P q (board b) 8 := by
  intro h
  have a := h false
  have b := h true
  rw [shared,late] at a b
  exact (by decide : next false≠next true) (a.symm.trans b)

end Rule30.Penta.Reed.Match
