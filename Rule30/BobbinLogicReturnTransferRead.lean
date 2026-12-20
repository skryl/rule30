import Rule30.BobbinLogicReturnTransferExit
import Rule30.BobbinLogicMaskRise

/-! A direct 31-sweep read removes the scale factor and the separator.
It can print one prescribed digit for every unit in the computed sum.
A concrete program then selects exhaustion by any mask on that sum. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (rep)
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def selectPath : Tape := [3,4,2,2,0,0,0,1,2,2,0,2,4,4,4,1,1,1,4,4,4,4,3,3,2,4,3,0,3,3]
def selectOut : Tape := [3,4,2,2,0,2,1,1,2,1,0,2,4,4,4,1,1,1,4,4,4,4,3,3,2,4,3,0,3,3]

def take (d : Digit) := selectPath++[d+1]
def leave (d : Digit) := selectOut++[d+1]

theorem unit (d : Digit) : Sends (take d) (Scale.unary 5) (take d) [d] := by
  have g : Sends selectPath (Scale.unary 5) selectPath [3,3,3,3,0,3] := by
    apply Reel.sound
    decide +kernel
  have h : send (d+1) [3,3,3,3,0,3]=⟨d+1,[d]⟩ := by decide +revert +kernel
  exact g.thenRun (Sends.row h)

theorem excess (d : Digit) : Sends (take d) [4] (leave d) [] := by
  have h : Sends selectPath [4] selectOut [] := by apply Reel.sound;decide +kernel
  exact h.thenRun (Sends.empty _)

theorem readout (d : Digit) (n : Nat) :
    Sends (take d) (Scale.unary (5*n+1)) (leave d) (ticks d n) := by
  have h := (Sends.join (Scale.copies (unit d) n) (excess d))
  rw [List.append_nil] at h
  rw [Scale.unary,Action.rep.back,Action.rep.mul]
  exact h

def output (d : Digit) (s : State) := (take d).tail++[s.write]
def program (d : Digit) (s : State) : State :=
  ⟨3,Drift.convert (leave d) (output d s) s.ones⟩

theorem direct (d : Digit) (s : State) (n : Nat) :
    turns (finish (program d s) n) 31=⟨s.write,ticks d n++s.ones⟩ := by
  have g := (readout d n).join (Drift.realizes (leave d) (output d s) s.ones rfl)
  have h := Scale.closes (p:=3) (q:=s.write) (i:=take d)
    (a:=Scale.unary (5*n+1)++Drift.convert (leave d) (output d s) s.ones)
    (by rw [g.1];rfl)
  rw [g.2] at h
  exact h

theorem total (d : Digit) (s : State) (x y : Nat) :
    turns (load (program d s) x y) (15*y+42)=⟨s.write,ticks d (x+y)++s.ones⟩ := by
  rw [show 15*y+42=15*y+11+31 by omega,turns.add,computed,direct]

def trial (f : Digit → Bool) := program 3 ⟨0,Reel.mask (Reel.index f)⟩

theorem skip (n : Nat) (w : Tape) :
    turn ⟨0,ticks 3 n++w⟩=turn ⟨phase n,w⟩ := by
  have e : ticks 3 n=Drift.shifts n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ticks,rep,←ticks,ih,Drift.shifts,Drift.shifts,List.replicate_succ];rfl
  rw [turn,e,send.append,Drift.moved,show ∀p : Digit, 0+p=p by decide];rfl

theorem decided (f : Digit → Bool) (x y : Nat) :
    Reel.chosen (f (phase (x+y))) (turns (load (trial f) x y) (15*y+48)) := by
  have g := Reel.select f (phase (x+y))
  rw [show 15*y+48=15*y+42+1+5 by omega,turns.add,turns.add,trial,total]
  change Reel.chosen _ (turns (turn ⟨0,ticks 3 (x+y)++Reel.mask (Reel.index f)⟩) 5)
  rw [skip]
  rw [show 6=1+5 by rfl,turns.add] at g
  exact g

theorem verdict (f : Digit → Bool) (x y : Nat) :
    (∃j,line source (literal (trial f) x y) j=[]) ↔ f (phase (x+y))=true := by
  rw [Fifo.halt,installed,Depth.drop _ (15*y+48)]
  exact (decided f x y).verdict

theorem unlimited (f : Digit → Bool) (x y : Nat) (h : f (phase (x+y))=false) (n : Nat) :
    let w := literal (trial f) x y
    n≤(Fifo.read w (stamp w (15*y+48+3*n))).ones.length := by
  dsimp only
  rw [Fifo.exact,installed,turns.add]
  have g := decided f x y
  rw [h] at g
  exact g.grows n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
