import Rule30.BobbinLogicTailTrioToggle
import Rule30.BobbinLogicTailTrioPopulation
import Rule30.ForwardLoomBobbinGearData

/-! A computed digit changes which process runs indefinitely on an
unread counter. One outcome issues the recurring clock 4200 from
a Gear trailer. The other writes a label per marker every three
sweeps. Neither outcome needs a horizon after the choice. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
open Drift (Sends)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word line)
open Control.Population (colony always)
open Gear (Index phi)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def rotor (i : Index) := Gear.row i ++ Gear.row (i+3) ++ Gear.row (i+2)
def label (i : Index) : Digit := [1,2,0,2][i.val]!
def idle (i : Index) (n : Nat) : State :=
  ⟨phi i,rep [label i] n ++ rotor i⟩

theorem cycle (i : Index) :
    Sends [phi i] (rotor i) [phi (i+1)] (rotor (i+1)) := by
  have a := (Gear.raw i).join (Gear.raw (i+3))
  rw [show i+3+3=i+2 by clear a; decide +revert] at a
  have z := a.join (Gear.raw (i+2))
  rw [show i+2+3=i+1 by clear a z; decide +revert,
      show i+3+1=i+1+3 by clear a z; decide +revert,
      show i+2+1=i+1+2 by clear a z; decide +revert] at z
  exact z

theorem issue (i : Index) (n : Nat) :
    turn (idle i n)=idle (i+1) n := by
  have h : Sends [phi i] [label i] [phi i] [label (i+1)] := by
    apply Reel.sound
    decide +revert +kernel
  have e := Sends.join (Scale.copies h n) (cycle i)
  exact Scale.Short.Maps.once e

theorem return4 (i : Index) (n : Nat) : turns (idle i n) 4=idle i n := by
  rw [turns,turns,turns,turns,turns,issue,issue,issue,issue]
  rw [show i+1+1+1+1=i by decide +revert]

theorem repeat4 (i : Index) (n t : Nat) : turns (idle i n) (4*t)=idle i n := by
  induction t with
  | zero => rfl
  | succ t h => rw [Nat.mul_succ,turns.add,h,return4]

def command : Command :=
  ⟨fun _ => [], fun b => if b then rotor 1 else [], fun _ => 4⟩

theorem trueCase (n : Nat) : result command true n = idle 1 n := rfl

theorem falseCase (n : Nat) : result command false n = colony n 0 := by
  change (⟨4,[] ++ packet n ++ []⟩ : State) = ⟨4,packet n⟩
  rw [List.nil_append,List.append_nil]

def showAt (b : Bool) (n k : Nat) :=
  if b then idle 1 n else colony n (4*k)

theorem sustained (b : Bool) (n k : Nat) :
    turns (result command b n) (12*k) = showAt b n k := by
  cases b
  · rw [falseCase,show 12*k=3*(4*k) by omega,always]
    rfl
  rw [trueCase,show 12*k=4*(3*k) by omega,repeat4]
  rfl

variable {s : Program} {t m x : Nat} {w : Word} {b : Bool}

theorem continuous (n : Nat)
    (h : Steps s t x w (digit (index b))) (l : w.length=m) :
    let a := initial s t m command n x
    ∀k,read a (stamp a (100*m+109+12*k)) = showAt b n k := by
  dsimp only
  have g := source command n h l
  dsimp only at g
  rw [Fifo.exact] at g
  intro k
  rw [Fifo.exact,turns.add,g,sustained]

theorem pair (n k : Nat) :
    let a := initial demo 0 2 command n 8
    let c := initial demo 0 2 command n 3
    read a (stamp a (309+12*k)) = idle 1 n ∧
    read c (stamp c (309+12*k)) = colony n (4*k) :=
  ⟨continuous (m:=2) n eight rfl k,continuous (m:=2) n three rfl k⟩

theorem drains (n : Nat)
    (h : Steps s t x w (digit (index b))) (l : w.length=m) :
    (∃j,line Bobbin.source (initial s t m command n x) j=[]) ↔ b=false ∧ n=0 := by
  have a := continuous n h l
  dsimp only at a
  rw [Fifo.halt]
  constructor
  · rintro ⟨v,z⟩
    have gone (j : Nat) :
        (turns (scan 0 (initial s t m command n x)) (v+j)).ones=[] := by
      induction j with
      | zero => exact z
      | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
    have f := a v
    rw [Fifo.exact] at f
    have e := gone (100*m+109+11*v)
    rw [show v+(100*m+109+11*v)=100*m+109+12*v by omega,f] at e
    cases b
    · have u := Control.Population.size n (4*v)
      change (colony n (4*v)).ones=[] at e
      rw [e,List.length_nil] at u
      exact ⟨rfl,(Nat.mul_eq_zero.mp u.symm).resolve_left (Nat.succ_ne_zero _)⟩
    change rep [label 1] n ++ rotor 1=[] at e
    have g : rotor 1 ≠ [] := by decide +kernel
    exact False.elim (g (List.append_eq_nil_iff.mp e).2)
  rintro ⟨rfl,rfl⟩
  have f := a 0
  rw [Fifo.exact] at f
  exact ⟨_,congrArg State.ones f⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
