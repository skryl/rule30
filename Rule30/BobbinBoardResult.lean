import Rule30.BobbinBoardReturn
import Rule30.BobbinBoardScale

/-! The full X-write family has literal input separation at all
widths, an exact offset interval and the limiting physical slope
of the entire receiver class. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass
open Queue.Binary (body)
open Watched (alarm)
set_option maxRecDepth 12000
set_option Elab.async false

variable {u v : Pairs}

theorem longer (l : u.length<v.length) :
    BoardBound.span (board u)<BoardBound.span (board v) := by
  apply BoardBound.increases (b:=board u) (d:=board v) l
  · change index u.length≤index v.length
    unfold index
    omega
  · change width u.length≤width v.length
    unfold width
    omega
  exact Nat.pow_le_pow_right (by decide : 0<2) (show 40*u.length+13≤40*v.length+13 by omega)

theorem sameWidth (l : u.length=v.length) :
    (board u).opening=(board v).opening ∧
    (board u).shift=(board v).shift ∧ (board u).due=(board v).due ∧
    (board u).cells=(board v).cells := by
  simp only [Board.opening,Board.due,Board.cells,Board.crown,Board.shift,Board.links,
    Board.station,Board.trigger,Board.land,Board.cut,Board.flight,Board.half,
    Board.release,Board.resolve,Board.unit,Board.scale,Board.size,Board.n,
    board,l,and_self]

theorem distinguish (h : row u=row v) : u=v := by
  rw [installed,installed] at h
  have a := BoardBound.last (board u)
  rw [h] at a
  have eq := BoardBound.uniqueLast a (BoardBound.last (board v))
  have l : u.length=v.length := by
    rcases Nat.lt_trichotomy u.length v.length with z|z|z
    · exact (Nat.ne_of_lt (longer z) eq).elim
    · exact z
    exact (Nat.ne_of_lt (longer z) eq.symm).elim
  obtain ⟨g,y,_⟩ := sameWidth l
  rw [Board.row,Board.row,y] at h
  have p : (board u).line=(board v).line := by
    funext i
    have s := congrFun h (i-(board v).shift)
    rw [Copper.place,Copper.place,show (board v).shift+(i-(board v).shift)=i by omega] at s
    exact s
  have q : (board u).scanned=(board v).scanned := by rw [Board.scanned,Board.scanned,g,p]
  have d : QueueVeto.Compare.edge (board u).n=QueueVeto.Compare.edge (board v).n :=
    congrArg _ l
  have r := (board u).startPins
  rw [q,d,Board.pins,d] at r
  refine QueueVeto.Clash.determines l r (board v).startPins ?_ ?_
  · rw [←d]
    exact CyclicScan.Duet.low _ _ _
  exact CyclicScan.Duet.low _ _ _

theorem minimum (n : Nat) :
    BoardBound.needed (index n) (width n) (endAt n)=(24*2^width n-131)/104 := by
  have u : endAt n-index n=width n+7 := by unfold endAt index width;omega
  rw [BoardBound.needed,u,Nat.pow_add,show (2^7:Nat)=128 from rfl]
  omega

theorem adjust {b : Board} {w : List Bool} (m : b.Matches w) (g : b.good=true)
    (a : BoardTail.onlyThree (BoardBound.tail b w)) (k : Nat) :
    let d := BoardBound.delay b k
    (d.Witness w ∧ BoardBound.Early d w) ↔
      BoardBound.needed b.index b.width (BoardBound.payoff b w)≤k ∧
        b.size+k≤body (BoardBound.post b w) := by
  have z : (BoardBound.delay b k).Matches w := ⟨m.active,m.front,m.bound⟩
  refine (BoardBound.interval z g).trans ?_
  exact and_iff_right a

theorem offsets (h : same u) (k : Nat) :
    let b := BoardBound.delay (board u) k
    (b.Witness (input u) ∧ BoardBound.Early b (input u)) ↔
      (24*2^width u.length-131)/104≤k ∧ 2^width u.length+k≤body (margin u++X) := by
  refine (adjust (matchesAt u) ((Mark.agrees u).mpr h) (calm u h) k).trans ?_
  rw [correctDay u h]
  have p : (board u).index=index u.length := rfl
  have q : (board u).width=width u.length := rfl
  rw [BoardBound.post,Board.size,p,q,born u h,minimum]

theorem limiting (p q c : Nat) (h : 4*p<13*q) :
    ∃ x : Pairs,same x ∧ (board x).Witness (input x) ∧
      (board x).trigger+72<Board.commandAt (input x) (index x.length+1) ∧
      Watched.Control.First (row x) (board x).due ∧
      p*BoardBound.span (board x)+c<q*(board x).due := by
  let x : Pairs := List.replicate (q+c) (false,false)
  have g : same x := by simp [x,same]
  refine ⟨x,g,certificate x,inside x g,?_,BoardBound.close p q c h ?_⟩
  · rw [installed]
    exact (board x).report ((Mark.agrees x).mpr g)
  change q+c≤width x.length
  rw [width,show x.length=q+c from List.length_replicate]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
