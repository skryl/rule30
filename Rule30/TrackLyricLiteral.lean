import Rule30.TrackLyricMaskedAlarm
import Rule30.TrackLyricIntervalCommand
import Rule30.TrackLyricIntervalLimit

/-! Load the literal Weave.input tape. Each slot consumes one raw
eight-rule command for the entire original tape. Only slots 16 mod
32 can set the flag. The mask is independent of the input. -/
namespace Rule30.TrackLyric.Literal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid
open Penta.Toll.East.StrikeGrid.Fifo
open Interval (source state writing rings)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 700

def mask (k : Nat) := decide (k%32=16)
def install (w : Word) := Masked.install mask (Weave.input w)
def dates (w : Word) (lag t : Nat) := ∃d,t=524288*(8*w.length+d)+lag
def event (w : Word) := 0<(Interval.selected w).count false

variable {w : Word} {k i : Nat}

theorem length (w : Word) : (source w).tape.length=8*w.length := Weave.length w

theorem original (w u : Word) (l : k<8*w.length) :
    let x := run ((install w).row u) (524288*k)
    let s := state w k
    s.phase.val=k%8 ∧ s.tape.head?=some (x 7) ∧
    writing w k=(if x 7 then (Latch.table Interval.payload).rules s.phase else []) ∧
    x 2=(!Masked.flag mask (Weave.input w) k) := by
  have h := Timing.cut (source w) k (by rw [length];exact l)
  have r : k<(Weave.input w).length := by rwa [Weave.length]
  obtain ⟨a,b⟩ := Masked.front mask u r
  dsimp only
  have g : (state w k).tape.head?=(Weave.input w)[k]? := h.2
  rw [List.getElem?_eq_getElem r,←a] at g
  refine ⟨?_,g,?_,b⟩
  · unfold state
    rw [h.1]
    change (0+k)%8=k%8
    rw [Nat.zero_add]
  rw [writing,g]
  simp [install]

theorem saved (w u : Word) (l : k+1<8*w.length) :
    let x := run ((install w).row u) (524288*k)
    let y := run ((install w).row u) (524288*(k+1))
    y 2=(x 2 && !(x 7 && mask k)) := by
  have g : k+1<(Weave.input w).length := by rwa [Weave.length]
  have r : k<(Weave.input w).length := by omega
  obtain ⟨a,b⟩ := Masked.front mask u r
  have c := (Masked.front mask u g).2
  dsimp only [install]
  rw [a,b,c,Masked.update mask r]
  simp

theorem positions (w : Word) :
    Masked.flag mask (Weave.input w) (Weave.input w).length=true ↔ event w := by
  rw [Masked.fires,event,List.count_pos_iff,List.mem_iff_getElem?,Interval.selected]
  simp only [Weave.length,pick_at_of_pos (by decide : 0<4),mask,decide_eq_true_eq]
  constructor
  · rintro ⟨k,l,t,m⟩
    let i := k/32
    have r : 4*i+2<w.length := by unfold i;omega
    have h := (Interval.twoCells r).1
    rw [show k=8*(4*i+2) by unfold i;omega,h] at t
    exact ⟨i,by rw [List.getElem?_eq_getElem r];simp_all⟩
  rintro ⟨i,h⟩
  have r : 4*i+2<w.length := by
    apply Classical.byContradiction;intro q
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  rw [List.getElem?_eq_getElem r] at h
  refine ⟨8*(4*i+2),by omega,?_,by omega⟩
  rw [(Interval.twoCells r).1,Option.some.inj h]
  rfl

theorem generated (l : 4*i+2<w.length) (h : w.length%4=1) (u : Word) :
    let k := 32*i+16
    let x := (install w).row u
    let j := Interval.command w i
    (state w j).tape.head?=some (run x (524288*k) 7) ∧
    (state w (j+1)).tape.head?=some (run x (524288*(k+1)) 7) ∧
    run x (524288*(k+1)) 2=(run x (524288*k) 2 && !(run x (524288*k) 7)) := by
  have a : 32*i+16<(Weave.input w).length := by rw [Weave.length];omega
  have b : 32*i+16+1<(Weave.input w).length := by rw [Weave.length];omega
  have x := (Masked.front mask u a).1
  have y := (Masked.front mask u b).1
  have z := saved (k:=32*i+16) w u (by omega)
  obtain ⟨_,c,_,d⟩ := Interval.pair h l
  obtain ⟨r,s⟩ := Interval.twoCells l
  rw [show 8*(4*i+2)=32*i+16 by omega,List.getElem?_eq_getElem a,←x] at r
  rw [show 8*(4*i+2)=32*i+16 by omega,List.getElem?_eq_getElem b,←y] at s
  dsimp only at z ⊢
  rw [mask,decide_eq_true (by omega : (32*i+16)%32=16),Bool.and_true] at z
  exact ⟨c.trans r.symm,d.trans s.symm,z⟩

end Rule30.TrackLyric.Literal
