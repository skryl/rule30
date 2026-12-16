import Rule30.ForwardLoomBraidBell110BobbinRead

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (compiled lag)
variable {w : Word} {k : Nat}

theorem firstShift (w : Word) (k : Nat) :
    FirstEmpty (compiled w) (lag w+k) ↔ FirstEmpty w k := by
  constructor
  · rintro ⟨a,b⟩
    rw [Fifo.shifted,Nat.add_sub_cancel_left] at b
    refine ⟨?_,b.2⟩
    intro i l g
    apply a (lag w+i) (by omega)
    rw [Fifo.shifted,Nat.add_sub_cancel_left]
    exact ⟨by omega,g⟩
  rintro ⟨a,b⟩
  refine ⟨?_,?_⟩
  · intro i l g
    obtain ⟨u,v⟩ := (Fifo.shifted w i).mp g
    exact a _ (by omega) v
  rw [Fifo.shifted,Nat.add_sub_cancel_left]
  exact ⟨by omega,b⟩

theorem firstExists (w : Word) (g : drains w) : ∃k,FirstEmpty w k := by
  obtain ⟨t,h⟩ := g
  induction t with
  | zero => exact ⟨0,fun _ l => (Nat.not_lt_zero _ l).elim,h⟩
  | succ t ih =>
    by_cases b : line source w t=[]
    · exact ih b
    refine ⟨t+1,?_,h⟩
    intro i l q
    have p := Bobbin.blank _ i (t-i) q
    rw [Nat.add_sub_of_le (by omega)] at p
    exact b p

theorem firstStop (n : Nat) (w : Word) (k t : Nat) :
    Stop (sender n w) (lag w+k) t ↔
      FirstEmpty w k ∧ t=Binary.elapsed source (compiled w) (lag w+k) := by
  rw [actualStop,firstShift]

theorem noEarly (n : Nat) (w : Word) (k t : Nat) (h : Stop (sender n w) k t) :
    lag w≤k :=
  ((Fifo.shifted w k).mp ((actualStop n w k t).mp h).1.2).1

theorem external (n : Nat) (w : Word) :
    (∃k t,Stop (sender n w) k t) ↔ drains w := by
  constructor
  · rintro ⟨k,t,h⟩
    exact (Fifo.equivalent w).mp ⟨_,((actualStop _ _ _ _).mp h).1.2⟩
  intro g
  obtain ⟨k,h⟩ := firstExists w g
  exact ⟨_,_,(firstStop n w k _).mpr ⟨h,rfl⟩⟩

theorem later (n : Nat) (w : Word) (i t : Nat)
    (h : Visit (sender n w) (lag w+i) t) (l : w.length≤i)
    (k : Nat) (v : Word) :
    let c := sender n w
    Binary.parse c 21 (c.row t) k v=true ↔ k=lag w+i ∧ v=line source w i := by
  rw [←Fifo.continued w _ l]
  exact noAmbiguity (loaded n w) rfl h k v

theorem ordinary (n : Nat) (w : Word) (u : Nat) (j : Int) :
    (sender n w).row u j=run (origin n w) (256*u) (j+↑(256*u:Nat)) := rfl

end Rule30.ForwardLoom.Bobbin.Port
