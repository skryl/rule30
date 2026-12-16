import Rule30.TrackLyricChaseTile
import Rule30.CompassQueueFlareDriftMeetWord

/-! The same pin launch has two all-tick moving detectors with identical
first contact. The straight line uses a twelve-bit spatial word. The bounded
periodic deviation uses a single positive bit. Neither observes the input
width. The periodic east gives later reports on the unmodified orbit. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Mill (First slide slideRun slideWord)
open Mill.Socket (bare)
open Center.Reverse (word)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x : Row} {t p : Nat}

theorem vacant (t : Nat) : ¬high bare t := by
  unfold high
  rw [Mill.Socket.orbit,same (j:=59) (phase t)]
  decide

theorem ordinary (t : Nat) : ¬signal bare t :=
  absent t (fun _ => Mill.Socket.orbit _ _)

theorem firstBit (s : Sent x p) (l : 0<p) : First (high x) (trial p) := by
  constructor
  · unfold high trial
    rw [position]
    have u := s.high (q:=0) (i:=p) l (by omega)
    rw [pointValue,point,Meet.offset,trial,show (8:Int)+(585+858*↑(0:Nat)+572*↑p)=
      593+572*↑p by omega] at u
    exact u
  intro t a h
  apply vacant t
  unfold high at *
  rwa [s.unchanged (earlier a)] at h

theorem flagAt (s : Sent x p) (l : 0<p) : signal x (trial p) := by
  have z := present (s.meets (q:=0) (i:=p) l (by omega))
  rw [localRow,slideRun,←run_add,slideWord,show 3+Meet.offset 0 p=577+↑(trial p) by
    unfold trial Meet.offset;omega] at z
  exact decode z

theorem flank (s : Sent x p) (l : 0<p) :
    Cut.PulseAt (slide (run x (572*p-19)) (598+572*↑p)) 9 false := by
  have u := s.leaves.flight (22*p-2)
  rw [←run_add,show 33+26*(22*p-2)=572*p-19 by omega,
    show Mill.base (station p)-13*↑(22*p-2:Nat)=9+(598+572*↑p) by
      unfold Mill.base station;omega,
    decide_eq_false (by omega : (22*p-2)%2≠1),Bool.false_xor] at u
  rw [Cut.PulseAt,slideWord]
  refine ⟨?_,u.2⟩
  intro j b
  rw [slide,u.1 _ (by omega)]
  congr 1;omega

theorem firstFlag (s : Sent x p) (l : 0<p) : First (signal x) (trial p) := by
  refine ⟨flagAt s l,?_⟩
  intro t a w
  unfold trial at a
  by_cases e : t+6≤572*p
  · apply absent t _ w
    intro i
    rw [s.unchanged (by unfold pos;omega),Mill.Socket.orbit]
  have g := leading w
  by_cases r : t<572*p+7
  · have z := approach (t:=t-(572*p-19)) (flank s l) (by omega) (by omega)
    rw [slideRun,←run_add,slideWord,Nat.add_sub_of_le (by omega : 572*p-19≤t),
      show (-40:Int)+↑(t-(572*p-19):Nat)+(598+572*↑p)=577+↑t by omega] at z
    exact z g
  have z := near (t:=t-(572*p+7)) (s.meets (q:=0) (i:=p) l (by omega)) (by omega)
  rw [localRow,slideRun,←run_add,slideWord,Nat.add_sub_of_le (by omega : 572*p+7≤t),
    show (-1:Int)+↑(t-(572*p+7):Nat)+Meet.offset 0 p=577+↑t by unfold Meet.offset;omega] at z
  exact z g

theorem exterior (w : Word) : ready (Meet.code.row w) w.length := by
  have eq (j : Int) (l : edge w.length<j) : Meet.code.row w j=bare j := by
    have a : ¬enabled w j=true := by
      intro h
      obtain ⟨k,_,u,_,v⟩ := Meet.unpack h
      unfold pos at u
      unfold edge at l
      omega
    rw [Meet.encoded,Meet.initial,if_neg a]
  intro j l
  rw [Ruler.same (a:=edge w.length+1) (x:=Meet.code.row w) (y:=bare)
    (fun i h => eq i (by omega)) 572 _ (by omega),eq j l,Ruler.frame,Mill.Socket.orbit,
    Mill.Socket.bare]
  exact same (by omega)

theorem trains {w : Word} (s : Sent (Meet.code.row w) p) (l : 0<p) (n : Nat) :
    let t := trial p+span w.length*n
    high (Meet.code.row w) t ∧ signal (Meet.code.row w) t :=
  ⟨(returns (exterior w) _ _).mpr (firstBit s l).1,
    (straight (exterior w) _ _).mpr (flagAt s l)⟩

end Rule30.TrackLyric.Chase
