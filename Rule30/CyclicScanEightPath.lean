import Rule30.CyclicScanEightTap
import Rule30.CyclicScanEightKeep

/-! Every pair of neighboring letters in every generation gives two samples on a single Rule 30 orbit. The first reports an AND. The second reports its effect, through the prefix carry, on the next letter's first generated child. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

namespace Grow


open Motion (Reads)
variable {b : Bool} {s : State} {n : Nat} {z y : Cell} {u v : Tape}

def probe (b : Bool) := if b then 7 else 5

def index (b : Bool) (s : State) (n : Nat) (u : Tape) :=
  date machine b s (n+1)+(24*u.length+12*count u+probe (!(side b n)))

theorem value (b : Bool) (z : Cell) :
    (tape b (issue table z))[probe b]?=some (active z) := by
  rcases z with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> decide +kernel

theorem within (b : Bool) (u v : Tape) (z : Cell) :
    (tape b (relay table (u++z::v)))[24*u.length+12*count u+probe b]?=some (active z) := by
  have h := value b z
  have l : probe b<(tape b (issue table z)).length := (List.getElem?_eq_some_iff.mp h).choose
  rw [relay,List.flatMap_append,←relay,List.flatMap_cons,tape,List.flatMap_append,←tape,
    ←tape,List.getElem?_append_right (by rw [charged];omega),charged,
    Nat.add_sub_cancel_left,tape,List.flatMap_append,←tape,List.getElem?_append_left l,h]

theorem physical (h : (orbit s n).2=u++z::v) (b : Bool) :
    Reads machine b s (index b s n u) (active z) := by
  apply Motion.atIndex
  rw [raw,matchOrbit,h]
  exact within _ _ _ _

def incoming (s : State) (n : Nat) (u : Tape) :=
  (walk table (orbit s n).1 u).1

def descendants (s : State) (n : Nat) (u : Tape) (z : Cell) :=
  (walk table (orbit s n).1 u).2 ++ block (incoming s n u) z

theorem nextGate (h : (orbit s n).2=u++z::y::v) :
    ∃w,(orbit s (n+1)).2=descendants s n u z ++
      mask (incoming s n u ^^ active z) y :: w := by
  rw [orbit,step,h,walk.append]
  dsimp only
  rw [opening,opening,expose ( _ ^^ _) y,List.cons_append]
  unfold descendants incoming
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem crossed (h : (orbit s n).2=u++z::y::v) (b : Bool) :
    Reads machine b s (index b s n u) (active z) ∧
    Reads machine b s (index b s (n+1) (descendants s n u z))
      (((incoming s n u ^^ active z) ^^ y.1) && y.2) := by
  obtain ⟨w,d⟩ := nextGate h
  exact ⟨physical h b,physical d b⟩

theorem nonlinear (a b c d : Bool) (v : Tape) :
    let s : State := (false,(a,b)::(c,d)::v)
    Reads machine false s (index false s 0 []) (a && b) ∧
      Reads machine false s (index false s 1 (block false (a,b)))
        (((a && b) ^^ c) && d) := by
  dsimp only
  have h := crossed (s:=(false,(a,b)::(c,d)::v)) (n:=0) (u:=[]) (z:=(a,b))
    (y:=(c,d)) (v:=v) rfl false
  simpa only [descendants,incoming,walk,List.nil_append,orbit,Bool.false_xor,active] using h

theorem quiet (b : Bool) (s : State) (h : s.2≠[]) :
    ¬Motion.report machine (Motion.seed machine b s) :=
  fun e => forever s h b ((Motion.detects _ _ _).mp e)

end Grow

end Rule30.CyclicScan.Coupled
