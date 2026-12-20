import Rule30.BobbinLogicReturnWingsSelectLive

/-! The second updated digit selects an instruction. The entire
first count arrives on the selected instruction's input, including
its newly generated cells and the branch's additional deposit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
open Drift (Sends)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def load (s : State) (n : Nat) := State.mk s.write (Reel.ticks 2 n ++ s.ones)

theorem execute {b : Bool} {n : Nat} (e : n%5=low b) (m : Nat) (f : Bool → State) :
    turns ⟨0,Tap.fields m n ++ dispatch f⟩ 37=load (f b) (m+gain b) := by
  have h := (keep e m).join (release b f)
  have g := Scale.closes (a:=Tap.fields m n ++ dispatch f) (i:=flow b)
    (p:=0) (q:=(f b).write) (by rw [h.1,flow,List.cons_append,List.append_assoc])
  rw [h.2,show (flow b).length=37 by cases b <;> rfl] at g
  exact g

def reply (k : Nat) := rep exit k ++ [2,2,1,0]

theorem echo (k : Nat) : 1::reply k=Tap.request k ++ [0] := by
  rw [reply,Tap.request,←List.cons_append,closes]
  simp only [List.append_assoc]
  rfl

def program (k : Nat) (f : Bool → State) :=
  Drift.convert (Tap.request k) (reply k) (dispatch f)

theorem ready (k m n : Nat) (f : Bool → State) :
    turns (board m n (program k f)) (6*k+4)=
      ⟨0,Tap.fields (m+3*k+3) (n+3*k) ++ dispatch f⟩ := by
  have e : Sends (Tap.request k) (program k f) (reply k) (dispatch f) :=
    Drift.realizes _ _ _ (by rw [(Tap.sizes k).1,reply,List.length_append,(duration k).2];rfl)
  have g := (Tap.load k m n).join e
  change Sends (Tap.request k) _ _ _ at g
  have h := Scale.closes (i:=Tap.request k) (p:=1) (q:=0)
    (a:=registers m n ++ program k f) (by rw [g.1,echo])
  rw [(Tap.sizes k).1,g.2] at h
  exact h

def time (k : Nat) := 6*k+4+37
def input (k m n : Nat) (f : Bool → State) := tape m n (program k f)
def amount (k m : Nat) (b : Bool) := m+3*k+3+gain b
def Hits (k n : Nat) (b : Bool) := (n+3*k)%5=low b

variable {b : Bool} {k n : Nat}

theorem selected (e : Hits k n b) (m : Nat) (f : Bool → State) :
    turns (scan 0 (input k m n f)) (time k)=load (f b) (amount k m b) := by
  rw [input,tape,Energy.install,time,turns.add]
  change turns (turns (board m n (program k f)) _) _=_
  rw [ready]
  exact execute e _ _

theorem binary (e : Hits k n b) (m : Nat) (f : Bool → State) :
    let w := input k m n f
    read w (stamp w (time k))=load (f b) (amount k m b) := by
  dsimp only
  rw [Fifo.exact,selected e]

theorem available (k : Nat) (b : Bool) : ∃n,Hits k n b := by
  refine ⟨2*k+low b,?_⟩
  unfold Hits
  cases b <;> simp only [low,Bool.false_eq_true,if_false,if_true] <;> omega

theorem generated : Hits 0 0 false ∧ Hits 1 0 true := ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Live
