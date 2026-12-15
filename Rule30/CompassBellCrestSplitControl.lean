import Rule30.CompassBellCrestSplitHead
import Rule30.CompassBellCrestSplitActive

/-!
One tick before each sampled phase 15, site −1 carries the head.
It enters the next update at zero with coefficient one. For
every true comparison and every tie, forcing this single input
to either value forces the corresponding next detector outcome.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Input
open Watched (alarm alarm_iff)
open Watched.Control.Seven (clock)
open Watched.Control.Seven.Edge

def gate (a : Input) (j : Nat) := run a.row (a.time j-1)
def force (y : Row) (b : Bool) : Row := fun i => if i= -1 then b else y i

variable {a : Input} {j : Nat}

theorem visible (e : a.Ready j) (g : 0<j) : a.gate j 0=true := by
  have x := a.bounded
  have b := enough a.h a.m
  have c := enough a.h a.n
  have k : (a.time j-1)%7≠0 := by
    unfold time deadline at *
    rw [if_neg (by omega : ¬j=0)]
    split <;> omega
  by_cases l : a.time j-1<deadline a.h a.n
  · have z : a.time j-1<deadline a.h a.m := by
      by_cases p : a.hit
      · have := early e p
        unfold time
        rw [if_neg (by omega : ¬j=0)]
        split <;> omega
      unfold deadline distance at *
      unfold hit at p;omega
    rw [gate,row,board,centerWindow (opening a.h a.m)
      (fun i t => (arrival a.h a.m).2 i (by omega)) l,clock,decide_eq_true k]
  have p : a.n≤a.m := by
    by_cases u : a.hit
    · have := early e u
      unfold hit at u
      unfold time at l
      unfold deadline distance at *
      rw [if_neg (by omega : ¬j=0)] at l
      split at l <;> omega
    exact Nat.le_of_not_gt u
  exact closed a.h a.m a.n _ p (Nat.le_of_not_gt l) 0

theorem atZero (e : a.Ready j) (g : 0<j) : a.scene j 0=(!a.scene j (-1)) := by
  have x := a.bounded
  have b := enough a.h a.m
  have c := enough a.h a.n
  by_cases l : j<a.checkAt
  · rw [ahead g l,scene,time,if_neg (by omega),if_pos l,row,board,
      centerWindow (opening a.h a.m)
        (fun i t => (arrival a.h a.m).2 i (by omega)) (by omega),
      clock,decide_eq_true (by omega)]
    rfl
  by_cases p : a.hit
  · have v := early e p
    rw [show j=a.checkAt by omega,received a p,scene,timeAt,row,board,
      centerWindow (opening a.h a.m) (arrival a.h a.m).2
        (by unfold deadline distance;unfold hit at p;omega),
      clock,decide_eq_false (by unfold deadline;omega)]
    rfl
  rw [declined p (by omega)]
  exact closed a.h a.m a.n _ (Nat.le_of_not_gt p) (by
    rw [time,if_neg (by omega),if_neg l]
    unfold deadline distance;unfold hit at p;omega) 0

theorem next (a : Input) (g : 0<j) : step (a.gate j)=a.scene j := by
  have v := a.strict g
  rw [gate,scene,←run,show (a.time j-1).succ=a.time j by omega]

theorem transfer (e : a.Ready j) (g : 0<j) : a.gate j (-1)=a.scene j (-1) := by
  have k := atZero e g
  rw [←a.next g,step,visible e g] at k
  change localRule (a.gate j (-1)) true _=(!localRule _ _ _) at k
  rw [←a.next g,step]
  simpa only [localRule,Bool.true_or,Bool.xor_true,Bool.not_not] using congrArg Bool.not k

theorem carries (e : a.Ready j) (q : (a.atStep j).phase=target.mark) :
    (a.atStep j).tape.head?=some (a.gate j (-1)) := by
  have k : j%36=15 := (a.phaseAt e).symm.trans (congrArg Fin.val q)
  rw [transfer e (by omega),head e q]
  have z := a.active e
  cases h : (a.atStep j).tape with
  | nil => contradiction
  | cons => rfl

theorem pretest (a : Input) :
    a.gate a.checkAt (-1)=decide a.hit := by
  exact Option.some.inj ((carries a.live a.candidate.1).symm.trans a.candidate.2)

theorem contactBits (p : a.m≤a.n) :
    a.gate a.checkAt 1=false ∧ a.gate a.checkAt 2=false := by
  let d := deadline a.h a.m-1
  have k : d+1=deadline a.h a.m := by
    have := enough a.h a.m
    unfold d;omega
  have f := arrival a.h a.m
  have z : ∀ i<d,¬alarm.fires (run (ship a.h a.m) i) := fun i g => f.2 i (by omega)
  have l : Live d (run (ship a.h a.m) d) :=
    ⟨(follows (opening a.h a.m) z 0).2,f.2 _ (by omega)⟩
  have e := (nextAlarm l).mp (by rw [←run,show d.succ=deadline a.h a.m from k];exact f.1)
  simp only [permit,wants,blocks,Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨r,v⟩ : ∃ r,deadline a.h a.n=d+r :=
    Nat.exists_eq_add_of_le (by unfold deadline distance at *;omega)
  rw [gate,timeAt,row,board,v,(follows (opening a.h a.m) z r).1]
  exact ⟨e.1.2,e.2⟩

theorem intervene (p : a.m≤a.n) (b : Bool) :
    alarm.fires (step (force (a.gate a.checkAt) b)) ↔ b=true := by
  have g : 0<a.checkAt := by have := a.bounded;omega
  have h := visible (a:=a) (j:=a.checkAt) a.live g
  obtain ⟨x,y⟩ := contactBits p
  rw [Watched.alarm_iff,step,step]
  change localRule b (a.gate a.checkAt 0) (a.gate a.checkAt 1)=false ∧
    localRule (a.gate a.checkAt 0) (a.gate a.checkAt 1) (a.gate a.checkAt 2)=true ↔ _
  rw [h,x,y]
  cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Input
