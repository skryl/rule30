import Rule30.QueueVetoGeneratedClock

/-! Fixed backgrounds and a uniform finite-patch encoder.
Only the initial length and the first literal symbol enter it. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def floor := west k-41*9
def width := (roof k-floor k).toNat

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := floor w.length+1
  data w := List.ofFn fun i : Fin (width w.length) =>
    start w.length (w.headD false) (floor w.length+1+↑i.val)

theorem aligned : Lower (start k b) (floor k) 0 :=
  (Coupler.downstream (left k b) 9).phase (by decide)

theorem installed : encoding.row (input b n)=start (count n) b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  simp only [length,show (input b n).headD false=b from rfl]
  by_cases j : i≤floor (count n)
  · rw [if_pos (by omega),wall_read]
    have a := aligned (count n) b (floor (count n)+1-i-1).toNat
    rw [show floor (count n)-↑(floor (count n)+1-i-1).toNat=i by omega] at a
    exact a.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,length,show (input b n).headD false=b from rfl,
      show floor (count n)+1+↑(i-(floor (count n)+1)).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn,width,length] at h
  rw [support _ _ _ (by omega)]
  simp [Period.read]

theorem common (i : Int) (l : i<ray (count n)-14 ∨ ray (count n)<i) :
    encoding.row (input false n) i=encoding.row (input true n) i := by
  rw [installed,installed,unchanged _ _ l]

theorem rightmost : Rightmost (encoding.row (input false n)) (encoding.row (input true n))
    ((sender false n).tap (rank (count n))) := by
  rw [installed,installed,sender,tap]
  exact distinct _

end Rule30.QueueVeto.Generated
