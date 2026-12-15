import Rule30.CopperEdge

/-! A common wait after the two append completions, independent
of which appendant was written. Clearance depth on the marked
run can be arbitrarily large. This does not schedule an alarm. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel body limit launch)
open Siren (flag encode)

def ceiling (j : Nat) (u : Word) (m : Nat) := limit j u+(12+m)

def standby (j : Nat) (u : Word) (m : Nat) :=
  2^(ceiling j u m)-launch j (u++flag)

def trial (q : Panel) (j : Nat) (u : Word) (m : Nat) (v : Word) :=
  q.after (q.deck j (u++v)) (standby j u m)

variable (q : Panel) (j : Nat) (u : Word) (m : Nat)

theorem before : launch j (u++flag)<2^ceiling j u m := by
  have a := Queue.range j u
  have b := Nat.mul_le_mul_left (2^limit j u)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤12+m))
  rw [ceiling,Nat.pow_add,Queue.added,show body flag=2484 from rfl]
  rw [show 2^12=4096 from rfl] at b
  omega

theorem lit : q.touch (trial q j u m flag) (ceiling j u m) := by
  rw [trial,standby,Queue.Panel.deck,q.clock,Nat.add_sub_of_le (Nat.le_of_lt (before j u m))]
  simpa using q.tagged (ceiling j u m) 0

theorem gap (w : Word) : limit j u+edge w+2≤ceiling j u m := by
  cases w with
  | nil => simp [edge,ceiling];omega
  | cons b w => cases b <;> simp [edge,ceiling] <;> omega

theorem ordinary (w : Word) :
    q.touch (trial q j u m (encode w)) (limit j u+edge w) := by
  have h := lit q j u m
  have e : Rightmost (trial q j u m flag) (trial q j u m (encode w))
      (q.tap (limit j u+edge w)) := sharp q j u w (q.P*standby j u m)
  obtain ⟨_,c,g,_⟩ := reach q _ (limit j u+edge w) _ h (gap j u m w)
  obtain ⟨a,b,_⟩ := q.geometry (limit j u+edge w)
  have y := (q.blank ..).mp c
  constructor
  · rw [q.blank]
    exact ⟨(e.2 _ (by omega)).symm.trans y.1,
      fun i z k => (e.2 i z).symm.trans (y.2 i z k)⟩
  cases z : trial q j u m (encode w) (q.tap (limit j u+edge w))
  · exact False.elim (e.1 (g.trans z.symm))
  rfl

end Rule30.Copper
