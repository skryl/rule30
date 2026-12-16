import Rule30.CopperGuardDuetVeto

/-!
A proof obligation for a source adapter. It gives the meaning
of the one matched head, and fits the halting launch before the
station reports. All nonterminating paths are unlimited.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Queue.Binary (State)

structure Witness (w : Word) : Prop extends b.Matches w where
  sound : ∀ i, CTS.halted (b.current w i) → b.good=true
  deadline : b.good=true → ∃ i, live b.program w i ∧ CTS.halted (b.current w i) ∧
    b.commandAt w i<b.due

def startAt (w : Word) (i : Nat) := if i=0 then 0 else b.commandAt w i

def Snapshot (w : Word) (i : Nat) (z : Row) :=
  let c := b.clock w
  let t := b.stamp w i
  let d := b.commandAt w i
  State c (b.current w i) t ∧
    (∀ j v, parse c (Queue.Fast.raw b.program).length (c.row t) j v=true ↔
        i=j ∧ v=(b.current w i).tape) ∧
    ∀ p, run z (d-b.startAt w i) (b.point d p)=c.row t p

variable {w : Word} {i : Nat}

theorem started (w : Word) (i : Nat) : b.startAt w i≤b.commandAt w i := by
  unfold startAt;split <;> omega

theorem snapshot (h : live b.program w i) :
    b.Snapshot w i (run b.row (b.startAt w i)) := by
  obtain ⟨e,f,g⟩ := Queue.Binary.reaches (b.initialAge w) h
  refine ⟨⟨i,e,f,g⟩,Queue.Binary.parsed _ f g,?_⟩
  intro p
  rw [←run_add,Nat.add_sub_of_le (b.started w i)]
  exact b.moving w i p

theorem orderedAt {j : Nat} (h : live b.program w j) (l : i<j) :
    b.commandAt w i<b.commandAt w j :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Queue.Binary.earlier (b.table w) (b.initialAge w) h l) _) b.speed

theorem Witness.within {b : Board} (g : b.Witness w) (h : live b.program w i) (q : b.good=true) :
    b.startAt w i<b.due := by
  obtain ⟨j,p,r,l⟩ := g.deadline q
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact Nat.lt_of_le_of_lt (b.started w i) (Nat.lt_trans (b.orderedAt p e) l)
  · rw [e]
    exact Nat.lt_of_le_of_lt (b.started w j) l
  exact (h _ e r).elim

theorem Matches.interval {b : Board} (g : b.Matches w) :
    b.commandAt w b.index=b.tick w ∧ b.tick w<b.opening ∧
    b.opening<b.visit ∧ b.visit<b.trigger := by
  refine ⟨g.launch,g.follow,?_,?_⟩
  · have := b.bounds.1
    unfold visit opening;omega
  have := b.timing.1
  unfold trigger;omega

end Rule30.Copper.GuardDuet.Board
