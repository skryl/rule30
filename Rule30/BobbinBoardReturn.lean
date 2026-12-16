import Rule30.BobbinBoardInstall
import Rule30.QueueVetoClashRows

/-! One fixed alarm, full unbounded mismatch runs, and a complete
five-cell append with a later physical parse of its returning high. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line)
open QueueVeto.Compare (Board)
open QueueVeto.Clash (flatten decode)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open Watched (alarm)
set_option maxRecDepth 12000
set_option Elab.async false

def encoding := Board.encode (fun w => board (decode w))
def row (u : Pairs) := encoding.row (flatten u)
def receiptIndex (n : Nat) := index n+width n+1

theorem boundaries : encoding.left.bits.length=533 ∧ encoding.right.bits=[false] := by
  refine ⟨?_,rfl⟩
  change Queue.Tower.Sentry.Canal.wall.bits.length=533
  rw [Queue.Tower.Sentry.Canal.wall,List.length_ofFn]

variable (u : Pairs)

theorem installed : row u=(board u).row := by
  rw [row,encoding,Board.encoded,QueueVeto.Clash.original]

theorem simulates : Board.simulation.Rel (CTS.initial source (input u)) (row u) := by
  rw [installed]
  exact (certificate u).begins

theorem detector :
    alarm.eventually (row u) ↔ ∃ i,line source (input u) i=[] := by
  rw [installed,Board.decision,empty,←Mark.agrees]
  rfl

theorem heartbeat :
    Failed (run (row u)) 0 ↔ ∃ i,line source (input u) i=[] := by
  rw [installed,Board.heartbeat,empty,←Mark.agrees]
  rfl

theorem fresh : (input u).length<index u.length := by
  rw [input,Fifo.load.length,(encoded u).1,index]
  omega

theorem physicalHead :
    let b := board u
    let t := Board.commandAt (input u) (index u.length)
    t<b.opening ∧ b.opening<b.visit ∧ b.visit<b.trigger ∧
    run (row u) t (b.point t b.pin)=(!QueueVeto.Compare.same u) ∧
    run (row u) b.visit (b.point b.visit b.pin)=(!QueueVeto.Compare.same u) ∧
    ∀ d,¬alarm.fires (b.veto d) := by
  have g := matchesAt u
  have p : Board.commandAt (input u) (index u.length)=(board u).tick (input u) := g.launch
  dsimp only
  rw [installed,p]
  exact ⟨g.interval.2.1,g.interval.2.2.1,g.interval.2.2.2,
    g.chain.1,g.chain.2.1,(board u).suppressed⟩

theorem through (i : Nat) (l : i≤endAt u.length) :
    Queue.Flare.Focus.Path.live source (input u) i := by
  intro j h e
  have := ((exactEnd u j).mp e).2
  omega

theorem readBack (h : same u) :
    let b := board u
    let i := receiptIndex u.length
    let w := input u
    let d := Board.commandAt w i
    ∀ j v,Queue.Binary.parse (b.clock w) (Queue.Fast.raw source).length
      (fun p => run (row u) d (b.point d p)) j v=true ↔ i=j ∧ v=P := by
  let b := board u
  let i := receiptIndex u.length
  have y : Queue.Flare.Focus.Path.live source (input u) i :=
    through u i (by unfold i receiptIndex index width endAt;omega)
  obtain ⟨_,e,g⟩ := Queue.Binary.reaches (b.initialAge (input u)) y
  have x := Queue.Binary.parsed _ e g
  have v : (Queue.Flare.Focus.Path.state source (input u) i).tape=P := (receipt u h).2.1
  rw [v] at x
  dsimp only
  rw [installed]
  simp only [Board.moving]
  exact x

theorem timeline (h : same u) :
    let b := board u
    let atCmd := Board.commandAt (input u)
    b.trigger+72<atCmd (index u.length+1) ∧
    atCmd (index u.length+1)<atCmd (receiptIndex u.length) ∧
    atCmd (receiptIndex u.length)<atCmd (endAt u.length) ∧
    atCmd (endAt u.length)<b.due ∧ Watched.Control.First (row u) b.due := by
  have e := through u (endAt u.length) (Nat.le_refl _)
  have r := through u (receiptIndex u.length) (by unfold receiptIndex index width endAt;omega)
  have z := (exactEnd u (endAt u.length)).mpr ⟨h,Nat.le_refl _⟩
  rw [installed]
  exact ⟨inside u h,(board u).orderedAt r (by unfold receiptIndex width;omega),
    (board u).orderedAt e (by unfold receiptIndex index width endAt;omega),
    (BoardBound.fits (board u) e z).mpr (Nat.le_of_eq (window u).symm),
    (board u).report ((Mark.agrees u).mpr h)⟩

theorem quietGrowth (h : ¬same u) (t : Nat) :
    ¬alarm.fires (run (row u) t) ∧ line source (input u) t≠[] ∧
    (read (input u) (stamp (input u) (5+3*t))).ones.length=(2*t+2)*(5*Mark.errors u) := by
  have z := mt (empty u).mp h
  exact ⟨fun a => z ((detector u).mp ⟨_,a⟩),fun a => z ⟨_,a⟩,growing u t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
