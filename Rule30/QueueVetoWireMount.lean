import Rule30.QueueVetoWireClock
import Rule30.QueueVetoRewritePast

/-! One finite patch for each source input, with a common
left and right period. The moving output coordinates are
read directly on the unedited Rule 30 row. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)

variable (w : Word)

def ticks := 2*slot w 0
def offset := 13-(9+ticks w)%13
def west : Int := -3-↑(ticks w)-41*↑(offset w)
def width := (0-west w).toNat

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start v := west v+1
  data v := List.ofFn fun i : Fin (width v) => start v (west v+1+↑i.val)

theorem left : Lower (start w) (west w) 0 := by
  have q : Lower (start w) (-3-↑(ticks w)) (9+ticks w) := by
    intro i
    change run Rewrite.anchor (ticks w) (-3-↑(ticks w)-↑i+↑(ticks w))=_
    rw [show -3-↑(ticks w)-↑i+↑(ticks w)=(-3:Int)-↑i by omega]
    exact Rewrite.wall _ _
  exact (Coupler.downstream q (offset w)).phase (by unfold offset;omega)

theorem blank (i : Int) (l : 0<i) : start w i=false := by
  rw [start,stage,(clock w.length).fixed _ _ (by change -1≤i;omega)]
  exact Rewrite.bounded Rewrite.top _ (by omega)

private theorem east (i : Nat) : Period.read ⟨[false],by decide⟩ i=false := by
  simp [Period.read]

theorem installed : encoding.row w=start w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases j : i≤west w
  · rw [if_pos (by omega),wall_read]
    have a := left w (west w+1-i-1).toNat
    rw [show west w-↑(west w+1-i-1).toNat=i by omega] at a
    exact a.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show west w+1+↑(i-(west w+1)).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn,width] at h
  rw [blank _ _ (by omega)]
  exact east _

def date := 2*elapsed program (pairs w) (2*w.length)
def output := stage w (2*w.length)

theorem arrival : frame (encoding.row w) (date w)=output w := by
  rw [installed]
  exact (aligned w _ (Nat.le_refl _)).2.2

theorem parsed : parse (clock w.length) 2 (output w) (2*w.length) w=true := by
  have h := (aligned w _ (Nat.le_refl _)).2.1
  rw [generated] at h
  exact h

def data := spell (binaryBias (clock w.length) (2*w.length)) [] w

theorem size : (data w).length=w.length := length _ _ _

theorem literal :
    Shows (output (data w)) (clock w.length) 1 (2*w.length+1) w := by
  have q := parsed (data w)
  rw [size] at q
  apply binaryProgram (p:=[]) (t:=[])
  rw [List.nil_append,List.append_nil]
  exact q

theorem programmed (i : Nat) (l : i<w.length) :
    run (encoding.row (data w)) (date (data w))
      ((clock w.length).tap (2*w.length+1+i)+↑(date (data w)))=w[i] := by
  have a := (literal w).read i l
  rw [←arrival,Nat.one_mul,frame] at a
  exact a

end Rule30.QueueVeto.Wire
