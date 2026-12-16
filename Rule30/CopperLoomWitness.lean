import Rule30.CopperLoomCost

/-! The same fixed trajectory exposes a late comparison bit on the way to the stationary detector. The source-time bound is a separate mathematical comparison, with no tag decoder in the alarm. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open Queue.Flare.Drift.Meet (pointValue after trial endTime)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open ForwardLoom.Bobbin (source)

def rank (i j : Nat) := min (tree (2*i)).length (tree (2*j)).length

theorem position (i j : Nat) : min (depth i) (depth j)=station (rank i j) := by
  unfold depth station rank;omega

theorem advance (i j : Nat) : 0<rank i j := by
  have a := List.length_pos_iff.mpr (Depth.large (2*i))
  have b := List.length_pos_iff.mpr (Depth.large (2*j))
  unfold rank;omega

theorem travelingBit {x : Row} (i j : Nat)
    (h : ∀z<base (max (depth i) (depth j))+43,x z=field i j z)
    {q n : Nat} (l : 0<n) (e : rank i j=q+n) :
    (i=j → Lyre.record x q n=150 ∧ pointValue x q n=true ∧ Quiet (after x q n)) ∧
    (i≠j → Lyre.record x q n=124 ∧ pointValue x q n=false ∧
      Hit (after x q n) (endTime (rank i j))) := by
  have p : inputs x (depth i) (depth j) := fun z f => h z (by unfold base at *;omega)
  have g := prepare p
  rw [position] at g
  constructor
  · intro u
    have a := (sameDepth i j).mpr u
    rw [decide_eq_true (by omega : depth i≤depth j),
      decide_eq_true (by omega : depth j≤depth i)] at g
    exact respond g l e
  intro u
  have a : depth i≠depth j := fun h => u ((sameDepth i j).mp h)
  exact withhold g (by simp;omega) (by simp;omega) l e

theorem chronology (i j : Nat) :
    let w := load (joined i j)
    let x := encoding.row (joined i j)
    let p := rank i j
    (pointValue x 0 p=true ↔ HiddenTile.Ivy.Fifo.line source w (trial p)=[]) ∧
    (pointValue x 0 p=true ↔ fires x) ∧
    ((∃t,double (after x 0 p) t) ↔ ¬fires x) := by
  dsimp only
  rw [installed,←(sensed (x:=field i j) i j (fun _ _ => rfl)).1]
  have u := travelingBit (x:=field i j) i j (fun _ _ => rfl) (advance i j)
    (q:=0) (by omega)
  by_cases b : i=j
  · subst j
    obtain ⟨s,v,c⟩ := emptyBy i
    have z := ForwardLoom.Bobbin.blank _ _ (trial (tree (2*i)).length-s) c
    rw [Nat.add_sub_of_le (by omega)] at z
    rw [show (tree (2*i)).length=rank i i by simp [rank]] at z
    have a := u.1 rfl
    exact ⟨iff_of_true a.2.1 z,iff_of_true a.2.1 rfl,
      iff_of_false (fun ⟨t,m⟩ => a.2.2.absent t m) (fun f => f rfl)⟩
  have a := u.2 b
  have c : pointValue (field i j) 0 (rank i j)≠true := by rw [a.2.1];decide
  exact ⟨iff_of_false c (fun z => b ((separated i j).mp ⟨_,z⟩)),
    iff_of_false c b,iff_of_true ⟨_,a.2.2.first.1⟩ b⟩

end Rule30.Copper.Loom
