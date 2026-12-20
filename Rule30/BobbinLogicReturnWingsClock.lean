import Rule30.BobbinLogicReturnWings
import Rule30.BobbinLogicEnergyResult

/-! A standalone finite run uses one programmed clock at the right.
The same device runs for all time given any invariant clock language
with the indicated phase rotation. This stronger premise is open. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
open Action (act below rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def exit : Tape := [2,2,4,2,0,1]
def board (m n : Nat) (c : Tape) : State := ⟨1,registers m n ++ c⟩

theorem closes (k : Nat) : 1 :: rep exit k=rep H k ++ [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Action.rep.back,Action.rep.back,←List.cons_append,ih,List.append_assoc,List.append_assoc]
    rfl

theorem duration (k : Nat) : (rep H k).length=6*k ∧ (rep exit k).length=6*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [rep,rep,List.length_append,List.length_append,ih.1,ih.2,
      show H.length=6 from rfl,show exit.length=6 from rfl]
    constructor <;> omega

theorem run {c d : Tape} {k : Nat} (clock : Sends (rep H k) c (rep exit k) d) (m n : Nat) :
    turns (board m n c) (6*k)=board (m+3*k) (n+3*k) d := by
  have e := (iterate m n k).join clock
  have g := Scale.closes (a:=registers m n ++ c) (i:=rep H k)
      (p:=1) (q:=1) (by rw [e.1,closes])
  rw [(duration k).1,e.2] at g
  exact g

def prepare (k : Nat) (d : Tape) := Drift.convert (rep H k) (rep exit k) d

theorem prepared (k : Nat) (d : Tape) :
    Sends (rep H k) (prepare k d) (rep exit k) d :=
  Drift.realizes _ _ _ ((duration k).1.trans (duration k).2.symm)

def tape (m n : Nat) (c : Tape) : Word := Energy.literal 1 (registers m n ++ c)

theorem sourceRun (k m n : Nat) (d : Tape) :
    let w := tape m n (prepare k d)
    read w (stamp w (6*k))=board (m+3*k) (n+3*k) d := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact run (prepared k d) m n

def Clock (R : Tape → Prop) := ∀c,R c → ∃d,R d ∧ Sends H c exit d

theorem sustained {R : Tape → Prop} (g : Clock R) {c : Tape} (h : R c) (k : Nat) :
    ∃d,R d ∧ Sends (rep H k) c (rep exit k) d := by
  induction k generalizing c with
  | zero => exact ⟨c,h,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨x,r,e⟩ := g _ h
    obtain ⟨d,l,f⟩ := ih r
    exact ⟨d,l,e.thenRun f⟩

theorem continuous {R : Tape → Prop} (g : Clock R) {c : Tape} (h : R c)
    (m n k : Nat) :
    ∃d,R d ∧ read (tape m n c) (stamp (tape m n c) (6*k))=
      board (m+3*k) (n+3*k) d := by
  obtain ⟨d,l,e⟩ := sustained g h k
  refine ⟨d,l,?_⟩
  rw [Fifo.exact,tape,Energy.install]
  exact run e m n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
