import Rule30.BobbinLogicTailTrioCost

/-! An independent data field passes every scheduled instruction
without any change of spelling. No part of it enters the controller
construction. The scheduled operations are still finite. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem preserve (w v : Word) :
    Sends (trace w) (v.map code) (trace w) (v.map code) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact (bank (index b) 46 v).thenRun ih

def seed (p : Program) (t n x : Nat) (v : Word) :=
  Trio.tape ((program p t n).load (v.map code)) x

theorem carried {p : Program} {t n x y : Nat} {w : Word} (v : Word)
    (h : Steps p t x w y) (l : w.length=n) :
    read (seed p t n x v) (stamp (seed p t n x v) (100*n))=board (v.map code) y := by
  rw [Fifo.exact,seed]
  have g (u : Tape) (a : Nat) : scan 0 (Trio.tape u a)=board u a := Energy.install _ _
  rw [g]
  exact works p t n h l (preserve w v)

theorem carriedSize (p : Program) (B : Nat) (h : ∀t,(one (p t)).width ≤ B)
    (t n x : Nat) (v : Word) :
    (seed p t n x v).length ≤ 35*x + 40*(n+1)^3*(B+4*allowance)+5*v.length := by
  let k := (n+1).log2
  have i : n+1<2^(k+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have j : 2^k≤n+1 := Nat.log2_self_le (by omega)
  have a := level p B h (k+1) t n (by omega)
  have e : 8^(k+1) ≤ 8*(n+1)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm _ 8,show 8^k=(2^k)^3 by
      rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j _)
  have b := Nat.mul_le_mul_right (B+4*allowance) e
  rw [seed,literalSize,loadSize,List.length_map,Nat.mul_assoc 40]
  rw [Nat.mul_assoc 8] at b
  omega

def demo : Program := fun _ => exampleOp

theorem two (v : Word) :
    read (seed demo 0 2 8 v) (stamp (seed demo 0 2 8 v) 200)=board (v.map code) 1 ∧
    read (seed demo 0 2 3 v) (stamp (seed demo 0 2 3 v) 200)=board (v.map code) 3 := by
  have g : Steps demo 0 8 [false,false] 1 :=
    .step (b:=false) (x:=1) (.step (b:=false) (x:=0) .done)
  have f : Steps demo 0 3 [false,true] 3 :=
    .step (b:=false) (x:=0) (.step (b:=true) (x:=0) .done)
  exact ⟨carried (n:=2) v g rfl,carried (n:=2) v f rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
