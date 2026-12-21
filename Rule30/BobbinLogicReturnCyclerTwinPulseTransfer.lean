import Rule30.BobbinLogicReturnCyclerTwinPulseGate

/-! A distinct branch uses every receiving high as data. Seven
sweeps leave a new active repeated block and no controller.
Further commands use consecutive digits of that bank's size. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false

def pathTwo : Tape := [1,1,3,3,0,1,1]
def fresh : Tape := [3,2]
def ladder : Tape := [0,1,2,3,4]

theorem stepFront : Sends pathTwo [2] pathTwo fresh := by
  apply Reel.sound
  decide +kernel

theorem consumed : Sends pathTwo [4,4] [1,3,3,0,1,1,3] [] := by
  apply Reel.sound
  decide +kernel

theorem exchanged (k : Nat) :
    let x := sourceWord k 2
    read x (stamp x 7)=⟨3,rep fresh k⟩ := by
  have h : Sends pathTwo (front k) pathTwo (rep fresh k) := Scale.copies stepFront k
  have j := h.join consumed
  have r : (1:Digit)::act (front k++[4,4]) pathTwo=pathTwo++[3] := by rw [j.1];rfl
  have z := Scale.closes r
  rw [j.2,List.append_nil] at z
  dsimp only
  rw [Fifo.exact,sourceWord,Energy.install]
  exact z

theorem direct (k : Nat) :
    let x := sourceWord k 2
    phase (stamp x 8)=3 ∧ line source x (stamp x 8)=children (rep fresh k) := by
  dsimp only
  constructor
  · rw [stamp,←scan.write,←Fifo.read,exchanged]
  rw [stamp,produced,exchanged]

theorem shift {u : Tape} (g : (send 0 u).write=1) (k : Nat) :
    (send 3 (rep u k)).write=3+phase k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep.back,send.append]
    change (send (send 3 (rep u k)).write u).write=_
    rw [Action.translate,ih,g,phase.add]
    exact (show ∀p : Digit,3+p+1=3+(p+1) by decide) _

theorem sweepFive (m : Nat) :
    let x := sourceWord (5*m) 2
    read x (stamp x 8)=⟨3,rep ladder m⟩ := by
  have j : Sends [3] (rep fresh 5) [3] ladder := by apply Reel.sound;decide +kernel
  have g := Scale.copies j m
  rw [←rep.mul] at g
  have u : (3:Digit)::act (rep fresh (5*m)) [3]=[3]++[3] := by rw [g.1];rfl
  have z := Scale.closes u
  rw [g.2] at z
  dsimp only
  rw [stamp,generation,exchanged]
  exact z

theorem digitOne (k : Nat) (a : 0<k) :
    let x := sourceWord k 2
    let b := stamp x 9
    phase b=3+phase k ∧ ∃v,line source x b=true::v ∧ line source x (b+1)=v++birth (3+phase k) := by
  let x := sourceWord k 2
  let b := stamp x 9
  have r : read x (stamp x 8)=send 3 (rep fresh k) := by rw [stamp,generation,exchanged];rfl
  have g : phase b=3+phase k := by
    rw [show b=stamp x (8+1) by rfl,stamp,←scan.write,←Fifo.read,r,shift (u:=fresh) rfl]
  have j : ∃v,line source x b=true::v := by
    rw [show b=stamp x (8+1) by rfl,stamp,produced,r]
    cases k with
    | zero => omega
    | succ k => exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := j
  refine ⟨g,_,e,?_⟩
  change line source x (b+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,e,←g]
  rfl

theorem digitTwo (m : Nat) (a : 0<m) :
    let x := sourceWord (5*m) 2
    let b := stamp x 10+1
    phase b=4+phase m ∧ ∃v,line source x b=true::v ∧ line source x (b+1)=v++birth (4+phase m) := by
  let x := sourceWord (5*m) 2
  let b := stamp x 10+1
  have r : read x (stamp x 9)=send 3 (rep ladder m) := by rw [stamp,generation,sweepFive];rfl
  have g : phase b=4+phase m := by
    rw [show b=stamp x (9+1)+1 by rfl,phase.add,stamp,←scan.write,←Fifo.read,r,
        shift (u:=ladder) rfl]
    exact (show ∀d : Digit,3+d+1=4+d by decide) _
  have j : ∃v,line source x b=true::v := by
    rw [show b=stamp x (9+1)+1 by rfl,HiddenTile.Ivy.Fifo.tick,stamp,produced,r]
    cases m with
    | zero => omega
    | succ m => exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := j
  refine ⟨g,_,e,?_⟩
  change line source x (b+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,e,←g]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
