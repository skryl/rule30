import Rule30.BobbinBoardInside
import Rule30.BobbinBoardEvidence
import Rule30.BobbinBoardCover

/-! Exact interval for the independent delay. A timely installation
can be synthesized from the positive head and one post-command
tape, without running the remainder. A late installation need not
have the same simple tail. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
open HiddenTile.Ivy.Fifo (Word line table)
open Rotor.Front.Pair.Compass.Queue.Binary (body)
open Fifo.BoardTail (onlyThree)
set_option Elab.async false

def post (b : Board) (w : Word) := line source w (b.index+1)

variable {b : Board} {w : Word}

theorem within (m : b.Matches w) :
    b.trigger+72<Board.commandAt w (b.index+1) ↔ b.size+b.k≤body (post b w) := by
  rw [triggerDate,nextDate m,post]
  constructor
  · intro h
    by_cases e : b.size+b.k≤body (line source w (b.index+1))
    · exact e
    have := Nat.mul_le_mul_left b.unit
      (show 2*(2*body (line source w (b.index+1))+5)≤9+4*(b.size+b.k) by omega)
    omega
  intro h
  have a := Nat.mul_le_mul_left b.unit
    (show 9+4*(b.size+b.k)+1≤2*(2*body (line source w (b.index+1))+5) by omega)
  rw [Nat.mul_add b.unit _ 1,Nat.mul_one] at a
  have := reserve b
  omega

theorem begins (m : b.Matches w) :
    Early b w ↔ b.trigger+72<Board.commandAt w (b.index+1) := by
  constructor
  · intro h
    exact (within m).mpr (by
      rw [Early,triggerDate,nextDate m] at h
      unfold post
      have := Nat.lt_of_mul_lt_mul_left
        (show b.unit*(9+4*(b.size+b.k))<b.unit*(2*(2*body (line source w (b.index+1))+5))
          by omega)
      omega)
  unfold Early
  omega

theorem interval (m : b.Matches w) (h : b.good=true) :
    (b.Witness w ∧ Early b w) ↔
    onlyThree (tail b w) ∧ needed b.index b.width (payoff b w)≤b.k ∧
      b.size+b.k≤body (post b w) := by
  have z := (begins m).trans (within m)
  constructor
  · rintro ⟨g,a⟩
    obtain ⟨p,r⟩ := (positive m a h).mp g
    exact ⟨p,r,z.mp a⟩
  rintro ⟨p,r,l⟩
  exact ⟨(positive m (z.mpr l) h).mpr ⟨p,r⟩,z.mpr l⟩

theorem possible (m : b.Matches w) (h : b.good=true) :
    (∃ k,(delay b k).Witness w ∧ Early (delay b k) w) ↔
      onlyThree (tail b w) ∧ b.size+needed b.index b.width (payoff b w)≤body (post b w) := by
  have q (k : Nat) : (delay b k).Matches w := ⟨m.active,m.front,m.bound⟩
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨p,r,l⟩ := (interval (q k) h).mp g
    exact ⟨p,Nat.le_trans (Nat.add_le_add_left r _) l⟩
  rintro ⟨p,l⟩
  let k := needed b.index b.width (payoff b w)
  exact ⟨k,(interval (q k) h).mpr ⟨p,Nat.le_refl _,l⟩⟩

def delayed : Board := ⟨[],19,1,3000,by decide⟩
def lateTape := Cover.raw 19 []

theorem lateEmpty (i : Nat) : line source lateTape i=[] ↔ 37≤i :=
  Fifo.BoardTail.Sharp.unique (t:=36) (by decide) rfl i

theorem exception :
    delayed.Witness lateTape ∧ ¬Early delayed lateTape ∧
    Fifo.phase delayed.index=4 ∧
    (∃ v,line source lateTape 22=true::v ∧ line source lateTape 23=v++X) := by
  have m : delayed.Matches lateTape := by
    refine ⟨?_,⟨[],rfl⟩,by decide⟩
    intro i l z
    have := (lateEmpty i).mp z
    change i<20 at l
    omega
  have g : delayed.Witness lateTape :=
    criterion.mpr ⟨m,fun _ => rfl,fun _ =>
      (lateEmpty _).mpr (by rw [horizonAt,feasible];decide)⟩
  exact ⟨g,fun a => impossiblePhase g a rfl rfl,rfl,⟨_,rfl,rfl⟩⟩

end Rule30.ForwardLoom.Bobbin.BoardBound
