import Rule30.BobbinBoardDates

/-! A complete positive-branch test and a uniform obstruction.
If the sender starts before the selected command completes then
every subsequent birth must consist of a single zero. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
open HiddenTile.Ivy.Fifo (Word line table)
open Rotor.Front.Pair.Compass
open Queue.Binary (age)
open Queue.Flare.Focus.Path (live)
open Fifo (read phase)
open Fifo.BoardTail (onlyThree)

def tail (b : Board) (w : Word) := (read w (b.index+1)).ones

def payoff (b : Board) (w : Word) :=
  b.index+1+(line source w (b.index+1)).length+(tail b w).length

variable {b : Board} {w v : Word}

theorem late (g : b.Witness w) (a : Early b w) (h : b.good=true) :
    ∃ i,b.index+1≤i ∧ line source w i=[] ∧
      age i []<130*age (b.index+1) (line source w (b.index+1)) := by
  obtain ⟨i,l,z,t⟩ := g.deadline h
  have m : b.index+1≤i := Nat.le_of_not_gt (fun e => g.active i e z)
  have f := Nat.lt_trans t (promptDate a)
  have e : line source w i=[] := z
  rw [date b l,e,date b g.active] at f
  exact ⟨i,m,e,by omega⟩

theorem atMostSix (g : b.Witness w) (a : Early b w) (h : b.good=true) :
    onlyThree (tail b w) ∧ (tail b w).length≤6 := by
  obtain ⟨i,l,z,f⟩ := late g a h
  obtain ⟨x,e⟩ := g.front
  rw [h] at e
  exact Fifo.BoardTail.quietTail l z f (Fifo.BoardTail.afterWrite e)

theorem atMostFive (g : b.Witness w) (a : Early b w) (h : b.good=true)
    (p : w.length<b.index+(b.tape w).length) :
    onlyThree (tail b w) ∧ (tail b w).length≤5 := by
  obtain ⟨i,l,z,f⟩ := late g a h
  obtain ⟨x,e⟩ := g.front
  rw [h] at e
  exact Fifo.BoardTail.fiveOnly e p l z f

theorem generated (g : b.Witness w) (a : Early b w) (h : b.good=true) (p : w.length≤b.index) :
    onlyThree (tail b w) ∧ (tail b w).length≤5 := by
  obtain ⟨x,e⟩ := g.front
  apply atMostFive g a h
  rw [e,List.length_cons]
  omega

theorem noFullWrite (g : b.Witness w) (a : Early b w) (h : b.good=true)
    (i : Nat) (l : b.index<i) (p : line source w i=true::v) :
    phase i=3 ∧ table source i=[false] := by
  obtain ⟨d,e⟩ := Fifo.BoardTail.quiet (atMostSix g a h).1 (i-(b.index+1))
  rw [Nat.add_sub_of_le l] at d e
  exact ⟨Fifo.BoardTail.high d p,e _ p⟩

theorem impossiblePhase (g : b.Witness w) (a : Early b w) (h : b.good=true) :
    phase b.index≠4 := by
  obtain ⟨x,e⟩ := g.front
  rw [h] at e
  exact Fifo.BoardTail.noFour e (atMostSix g a h).1

theorem exactPayoff (m : b.Matches w) (g : onlyThree (tail b w)) (i : Nat) :
    line source w i=[] ↔ payoff b w≤i := by
  let t := b.index+1
  have h : onlyThree (read w t).ones := g
  have p := Fifo.BoardTail.simple h (read w t).write
  have z := Fifo.produced w (t+(line source w t).length)
  rw [Fifo.generation,Fifo.turn,p.2,Fifo.produced w t,p.1] at z
  constructor
  · intro e
    have l : t≤i := Nat.le_of_not_gt (fun s => m.active i s e)
    have d := Fifo.BoardTail.twoWaves l e
    have y := Fifo.BoardTail.enough (read w t).write (read w t).ones
    change t+(line source w t).length+(read w t).ones.length≤i
    omega
  intro l
  have u := Bobbin.blank w (payoff b w) (i-payoff b w) z
  rwa [Nat.add_sub_of_le l] at u

/-- Finite test for attaching the positive branch, using just the
post-command tape and the installer parameters. -/
theorem positive (m : b.Matches w) (a : Early b w) (h : b.good=true) :
    b.Witness w ↔ onlyThree (tail b w) ∧ needed b.index b.width (payoff b w)≤b.k := by
  rw [←minimum]
  constructor
  · intro g
    have u := (atMostSix g a h).1
    exact ⟨u,(exactPayoff m u _).mp ((criterion.mp g).2.2 h)⟩
  rintro ⟨g,l⟩
  exact criterion.mpr ⟨m,fun _ => h,fun _ => (exactPayoff m g _).mpr l⟩

end Rule30.ForwardLoom.Bobbin.BoardBound
