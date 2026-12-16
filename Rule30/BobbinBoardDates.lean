import Rule30.BobbinBoardSpan
import Rule30.BobbinBoardGenerated

/-! Characterize every source tape that can be attached to this
installer. The offset changes the deadline but neither the tested
head nor the halting predicate it must have already predicted. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Binary (age)
set_option maxRecDepth 12000
set_option Elab.async false

def Stops (w : Word) := ∃ i,line source w i=[]
def horizonAt (b : Board) := horizon b.index b.width b.k
def Early (b : Board) (w : Word) := b.trigger<Board.commandAt w (b.index+1)

variable {b : Board} {w : Word} {i t : Nat}

theorem firstStop (h : line source w t=[]) :
    ∃ i,i≤t ∧ Queue.Flare.Focus.Path.live source w i ∧ line source w i=[] := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases v : ∃ j,j<t ∧ line source w j=[]
    · obtain ⟨j,l,e⟩ := v
      obtain ⟨i,a,x,y⟩ := ih j l e
      exact ⟨i,by omega,x,y⟩
    exact ⟨t,Nat.le_refl _,fun i l q => v ⟨i,l,q⟩,h⟩

theorem date (b : Board) (v : Queue.Flare.Focus.Path.live source w i) :
    Board.commandAt w i=65536*age i (line source w i) := by
  have g := (Queue.Binary.reaches (b.initialAge w) v).2.1
  change Board.epoch w+Board.stamp w i=age i (line source w i) at g
  rw [Board.commandAt,g,QueueVeto.Bobbin.rateEq]

theorem receiver (b : Board) : b.due=deadline b.index b.width b.k := by
  have e : b.unit*(1+4*(b.size+1+b.k))+4*b.unit=b.unit*(9+4*(b.size+b.k)) := by
    rw [Nat.mul_comm 4 b.unit,←Nat.mul_add]
    exact congrArg (b.unit*·) (by omega)
  rw [Board.due,Board.links,Board.trigger,Board.land,Board.release,b.duration.2,e]
  rw [Board.unit,Board.scale,Board.size,QueueVeto.Bobbin.rateEq,show (2^16:Nat)=65536 from rfl,deadline]
  omega

theorem atEnd (b : Board) (v : Queue.Flare.Focus.Path.live source w i) (z : line source w i=[]) :
    Board.commandAt w i=emptyDate i := by
  rw [date b v,z]
  rfl

theorem fits (b : Board) (v : Queue.Flare.Focus.Path.live source w i) (z : line source w i=[]) :
    Board.commandAt w i<b.due ↔ i≤horizonAt b := by
  rw [atEnd b v z,receiver,horizonAt,timely]

theorem criterion :
    b.Witness w ↔ b.Matches w ∧ (Stops w → b.good=true) ∧
      (b.good=true → line source w (horizonAt b)=[]) := by
  constructor
  · intro g
    refine ⟨g.toMatches,fun ⟨i,h⟩ => g.sound i h,fun q => ?_⟩
    obtain ⟨j,v,z,d⟩ := g.deadline q
    have l := (fits b v z).mp d
    have a := Bobbin.blank w j (horizonAt b-j) z
    rwa [Nat.add_sub_of_le l] at a
  rintro ⟨m,s,d⟩
  refine ⟨m,fun j h => s ⟨j,h⟩,fun q => ?_⟩
  obtain ⟨j,l,v,z⟩ := firstStop (d q)
  exact ⟨j,v,z,(fits b v z).mpr l⟩

theorem anyOffset :
    (∃ k,(delay b k).Witness w) ↔ b.Matches w ∧ (Stops w ↔ b.good=true) := by
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨m,s,d⟩ := criterion.mp g
    exact ⟨⟨m.active,m.front,m.bound⟩,s,fun q => ⟨_,d q⟩⟩
  rintro ⟨m,a⟩
  cases h : b.good
  · exact ⟨0,criterion.mpr ⟨⟨m.active,m.front,m.bound⟩,a.mp,
      fun q => (Bool.noConfusion (h.symm.trans q))⟩⟩
  obtain ⟨j,z⟩ := a.mpr h
  let k := needed b.index b.width j
  have t : j≤horizonAt (delay b k) := (minimum _ _ _ _).mpr (Nat.le_refl _)
  have g := Bobbin.blank w j (horizonAt (delay b k)-j) z
  rw [Nat.add_sub_of_le t] at g
  exact ⟨k,criterion.mpr ⟨⟨m.active,m.front,m.bound⟩,a.mp,fun _ => g⟩⟩

theorem byEncoding {e : Encoding} {u : Word} (h : ∃ c : Board,e.row u=c.row ∧ c.Witness w) :
    Stops w ↔ line source w (commandBudget e u)=[] := by
  obtain ⟨c,row,g⟩ := h
  refine ⟨fun s => ?_,fun z => ⟨_,z⟩⟩
  obtain ⟨j,v,z,d⟩ := g.deadline ((criterion.mp g).2.1 s)
  have a : Last (e.row u) (span c) := by rw [row];exact last c
  rw [atEnd c v z] at d
  have l := bySpan a (visible c) d
  have y := Bobbin.blank w j (commandBudget e u-j) z
  rwa [Nat.add_sub_of_le l] at y

theorem promptDate (h : Early b w) : b.due<130*Board.commandAt w (b.index+1) := by
  have e : ∃ n,b.trigger=65536*n+2 := by
    refine ⟨b.scale*(1+4*(b.size+1+b.k))+4*b.scale,?_⟩
    rw [Board.trigger,Board.land,Board.release,b.duration.2,Board.unit,
      QueueVeto.Bobbin.rateEq,Nat.mul_add 65536,Nat.mul_assoc,
      Nat.mul_left_comm 4]
  obtain ⟨n,f⟩ := e
  rw [Early,f,Board.commandAt,QueueVeto.Bobbin.rateEq] at h
  rw [Board.due,Board.links,f,Board.commandAt,QueueVeto.Bobbin.rateEq]
  omega

end Rule30.ForwardLoom.Bobbin.BoardBound
