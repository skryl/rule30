import Rule30.BobbinLaceMarkResult
import Rule30.QueueVetoCrossFuture

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! A single diagnostic change at the crossing rules out the
correct command address at every later authentic launch and prevents
the alarm permanently. The original orbit includes its empty parse. -/
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass hiding after bit
open QueueVeto.Bobbin (program)
open Queue.Binary (parse)
open Watched (alarm)

variable (u : Pairs) (k : Nat)

theorem cut (h : same u) (a : k<2^(20*u.length+9)) :
    let b := board u k
    let w := input u
    let d := endAt u.length
    let t := Board.commandAt w d
    (∀j v,parse (b.clock w) (Queue.Fast.raw program).length
      (b.view (run (row u k)) t) j v=true ↔ d=j ∧ v=[]) ∧
    (∀i, index u.length<i → i≤d → ∀m v,
      ¬parse (b.clock w) m (b.view b.veto (Board.commandAt w i)) i v=true) ∧
    (∀s, ¬alarm.fires (b.veto s)) := by
  rw [installed]
  let b := board u k
  have d : b.visit≤Board.commandAt (input u) b.index.succ := by
    have p := (matchesAt u k).interval.2.2.2
    have q := inTime u k h a
    change (board u k).visit≤Board.commandAt (input u) (index u.length+1)
    omega
  refine ⟨?_,fun i l v => b.invalid d l (through u _ (fun _ => v)),b.suppressed⟩
  intro j v
  have p := b.authentic (through u (endAt u.length) (fun _ => Nat.le_refl _)) j v
  have e : (Board.current (input u) (endAt u.length)).tape=[] :=
    (exactEnd u _).mpr ⟨h,Nat.le_refl _⟩
  rw [e] at p
  exact p

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
