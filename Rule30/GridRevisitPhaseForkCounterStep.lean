import Rule30.GridRevisitPhaseForkCounterStage

/-!
A restricted unbounded counter. The time carries the whole number and
the pulse also carries a redundant zero flag. The next instruction
has two independent bits. A zero selects the first, a positive count
selects the second, and that bit is added to the number. The zero flag
is updated on the same orbit, without a deadline or a loss of delay.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Fetch (Signal)

structure Cmd where
  zero : Bool
  positive : Bool
  deriving DecidableEq

def Cmd.add (a : Cmd) (n : Nat) := if n=0 then a.zero else a.positive
def Cmd.next (a : Cmd) (n : Nat) := n+(a.add n).toNat
def Cmd.op (a : Cmd) : Fetch.Job := ⟨[],.load (!a.zero)⟩

def At (x : Row) (j : Int) (t n : Nat) :=
  Signal x j 24 (t+34*n) (decide (n=0))

def Block (x : Row) (j : Int) (a : Cmd) :=
  Cell x j 24 a.positive ∧
  Xor.Cell x (j-5511) 109 true ∧
  Fetch.Chain x (j-11022) 194 [a.op] ∧
  Xor.Cell x (j-24442) 207 false ∧
  Fetch.Stock x (j-29953) 292 Xor.pad

variable {x : Row} {j : Int} {t n : Nat} {a : Cmd} {d : Bool}

theorem At.raw (h : At x j t n) : frame x t j=decide (n≠0) := by
  by_cases b : n=0
  · subst n
    have z := h.2.1 0 (by decide)
    rw [show t+34*0+lag (decide (0=0))=t by simp [lag],
      Int.natCast_zero,Int.add_zero] at z
    exact z.trans (by decide)
  have e := h.2.2
  have g : (24+t)%34=18 := by
    rw [decide_eq_false b,show lag false=12 by rfl,
      show (out false).phase=30 by rfl] at e
    omega
  obtain ⟨q,u,v⟩ := (h.1 t (by omega)).small
  have z := u 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  rw [pair,g] at v
  rw [decide_eq_true b]
  exact z.trans ((by decide : ∀q : Fin 4,eff q.val=pair 18 → q.val.testBit 0=true) q v)

theorem Block.control (h : Block x j a) (r : At x j t n) :
    Tap.Core (frame x (t+34*n+500)) (j-1194) (decide (n=0)) ∧
    frame x (t+34*n+500) (j-675)=(!frame x t j) := by
  have z := (Fetch.sample r h.1.1).1
  refine ⟨z,?_⟩
  rw [r.raw,show j-675=j-1194+519 by omega,z.raw]
  simp

theorem Cmd.right (a : Cmd) (d : Bool) :
    a.op.eval (d ^^ true)=(d && !a.zero) ∧
    a.op.cost (d ^^ true)=10051+34*d.toNat := by
  cases a with
  | mk a b => cases a <;> cases b <;> cases d <;> decide

theorem Block.finish (h : Block x j a) (r : Signal x (j-5511) 109 t d) :
    Signal x (j-30691) 24
      (t+Xor.period d+(10051+34*d.toNat)+Xor.period (d && !a.zero)+540)
      (d && !a.zero) := by
  obtain ⟨_,b,c,e,f⟩ := h
  have z := b.pass r
  rw [show j-5511-5511=j-11022 by omega] at z
  have u := c.step z
  rw [(a.right d).1,(a.right d).2,show a.op.finish (j-11022)=j-24442 by
    unfold Fetch.Job.finish;rw [show a.op.size=12226 by rfl];omega] at u
  have g := e.pass u
  rw [show j-24442-5511=j-29953 by omega,Bool.xor_false] at g
  have k := pad_pass f g
  rw [show j-29953-738=j-30691 by omega] at k
  exact k.rephase (by decide)

theorem arithmetic (a : Cmd) (n t : Nat) :
    let d := decide (n=0)
    (d && !a.zero)=decide (a.next n=0) ∧
    t+34*n+period a.positive d+Xor.period d+(10051+34*d.toNat)+
      Xor.period (d && !a.zero)+540=t+22950+34*a.next n := by
  cases a with
  | mk a b =>
    cases a <;> cases b <;> cases n <;>
      simp [Cmd.next,Cmd.add,period,Xor.period] <;> omega

theorem Block.step (h : Block x j a) (r : At x j t n) :
    At x (j-30691) (t+22950) (a.next n) := by
  have z := h.finish (h.1.pass r)
  obtain ⟨e,g⟩ := arithmetic a n t
  rw [g,e] at z
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
