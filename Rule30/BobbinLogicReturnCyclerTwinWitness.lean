import Rule30.BobbinLogicReturnCyclerTwinDemo

/-! A shared installation. The western prefix, including the
current symbol, is stored once in the returning bank. The input
to its right is tested at the first call. The nonterminal case
returns the entire bank literally at every subsequent call. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
open HiddenTile.Ivy.Fifo (line)
open Turing
set_option Elab.async false
set_option maxRecDepth 24000

def input (n m : Nat) := Energy.literal 4 (frame n m)

theorem initial (b : Bool) (west east : List Bool) :
    install table program ⟨0,b,west,east⟩=input (number 5 (b::west)) (number 5 east) := by
  change Energy.literal 4 (word (tag (ask b)) (number 5 west) (number 5 east))=_
  rw [askWord]
  rfl

theorem allTapes (b : Bool) (west east : List Bool) (n : Nat) :
    flagged program (input (number 5 (b::west)) (number 5 east)) 0 n ↔
      HaltsBy table ⟨0,b,west,east⟩ n := by
  rw [←initial]
  exact simulation _ _

theorem firstPass (n y : Nat) :
    turns ⟨4,frame n (5*y)⟩ 7=⟨4,bare n⟩ := by
  have e := pass n y
  have k : 4::Action.act (frame n (5*y)) low=low++[4] := by rw [e.1];rfl
  have t := Scale.closes k
  rw [e.2] at t
  exact t

theorem again (n : Nat) : turns ⟨4,bare n⟩ 7=⟨4,bare n⟩ := by
  have e := play n
  have k : 4::Action.act (bare n) low=low++[4] := by rw [e.1];rfl
  have t := Scale.closes k
  rw [e.2] at t
  exact t

theorem retained (n y j : Nat) :
    read (input n (5*y)) (stamp (input n (5*y)) (7*(j+1)))=⟨4,bare n⟩ := by
  rw [Fifo.exact,input,Energy.install]
  induction j with
  | zero => exact firstPass _ _
  | succ j ih => rw [Nat.mul_succ,turns.add,ih,again]

theorem quietAt (n y j : Nat) :
    (line source (input n (5*y)) (stamp (input n (5*y)) (7*j+1)))[2]?=some false := by
  rw [stamp,produced]
  cases j with
  | zero =>
    rw [Fifo.exact,input,Energy.install,Nat.mul_zero,turns]
    rfl
  | succ j => rw [retained];rfl

theorem loudAt (n y : Nat) :
    (line source (input n (5*y+1)) (stamp (input n (5*y+1)) 8))[2]?=some true := by
  have k : 4::Action.act (frame n (5*y+1)) high=high++[0] := by rw [fail];rfl
  have z := Scale.closes k
  rw [show high.length=7 from rfl] at z
  rw [show 8=7+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install,z]
  have i : frame n (5*y+1) = prefixWord++(bank n++count (5*y+1)++tail) :=
    by simp only [frame,List.append_assoc]
  rw [i,Action.below.product,terminal.2]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
