import Rule30.BobbinSeamRelay
import Rule30.BobbinHingeResult

/-! On any nonempty return of optional pulses, both five-apart generated sites can be varied independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def pairEdit (a b c d : Bool) := c::(saved a b).set 4 d

theorem originalPair (a b : Bool) :
    (saved a b)[4]?=some (a && b) ∧
    pairEdit a b (a || b) (a && b)=(a || b)::saved a b := by
  cases a <;> cases b <;> decide +kernel

theorem onlyPair (a b c d : Bool) (i : Nat) :
    (pairEdit a b c d)[i]?=if i=0 then some c else if i=5 then some d
      else (line source (input a b) 235)[i]? := by
  rw [(fresh _ _).1]
  cases i with
  | zero => rfl
  | succ i =>
    rw [pairEdit,List.getElem?_cons_succ,List.getElem?_set,
      if_neg (show i+1≠0 by omega),List.getElem?_cons_succ]
    have l : 4<(saved a b).length := List.getElem?_eq_some_iff.mp
      (originalPair _ _).1 |>.choose
    split <;> split <;> try rfl
    all_goals omega

theorem pairState (a b c d : Bool) (e : (a || b)=true) :
    scan 0 (pairEdit a b c d)=read (input c d) 235 := by
  rw [read,(fresh _ _).1]
  cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide +kernel

theorem transferred {u : Nat} (e : read w t=read w' u)
    (g : Pops.Growing w') : Pops.Growing w := by
  have a : phase (Pops.frontier w t)=phase (Pops.frontier w' u) := by
    rw [Pops.frontier.phaseAt,Pops.frontier.phaseAt,e]
  have b : line source w (Pops.frontier w t)=line source w' (Pops.frontier w' u) := by
    rw [Pops.frontier,Pops.frontier,produced,produced,e]
  intro T L
  obtain ⟨i,l,r⟩ := g (Pops.frontier w' u+T) L
  refine ⟨Pops.frontier w t+(i-Pops.frontier w' u),by omega,?_⟩
  rwa [Circuit.follows a b,Nat.add_sub_of_le (by omega)]

theorem joint (a b c d : Bool) (e : (a || b)=true) (p : phase t=0)
    (h : line source w t=pairEdit a b c d) :
    ((∃ i,line source w i=[]) ↔ (c ^^ d)=true) ∧
    ((c ^^ d)=false → Pops.Growing w) := by
  have u : read w t=read (input c d) 235 := by
    rw [read,h,p,pairState _ _ _ _ e]
  exact ⟨by rw [Duet.rest w t,u,←Duet.rest];exact (answer _ _).1,
    fun l => transferred u ((answer _ _).2.1 l)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
