import Rule30.QueueVetoRewriteAlarm

/-! One finite-patch encoder on fixed periodic backgrounds.
Its parameters use the word length and the first input cell. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat) (b : Bool)

def floor := west n-41*9
def width := (roof n+2-floor n).toNat
def index (w : Word) := (w.length-6)/2

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := floor (index w)+1
  data w := List.ofFn fun i : Fin (width (index w)) =>
    start (index w) (w.headD false) (floor (index w)+1+↑i.val)

theorem aligned : Lower (start n b) (floor n) 0 :=
  (Coupler.downstream (left n b) 9).phase (by decide)

theorem indexed : index (input b n)=n := by
  rw [index,length,count]
  omega

private theorem blankEast (i : Nat) : Period.read ⟨[false],by decide⟩ i=false := by
  simp [Period.read]

theorem installed : encoding.row (input b n)=start n b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  simp only [indexed,show (input b n).headD false=b from rfl]
  by_cases j : i≤floor n
  · rw [if_pos (by omega),wall_read]
    have a := aligned n b (floor n+1-i-1).toNat
    rw [show floor n-↑(floor n+1-i-1).toNat=i by omega] at a
    exact a.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,indexed,show (input b n).headD false=b from rfl,
      show floor n+1+↑(i-(floor n+1)).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn,width,indexed] at h
  rw [support _ _ _ (by omega)]
  exact blankEast _

theorem rightmost : Rightmost (encoding.row (input false n)) (encoding.row (input true n))
    ((sender n false).tap (rank n)) := by
  rw [installed,installed,tap]
  exact separate n

end Rule30.QueueVeto.Rewrite
