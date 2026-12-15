import Rule30.ForwardLoomMedianAlarm

/-! The bit immediately before the stationary sender carries
the complemented result. A single intervention there reverses
the stationary outcome on every input. -/
namespace Rule30.ForwardLoom.Toll.Port
open HiddenTile
open Sieve.Gate (menu)

variable (p : Port)

def commit := p.join+Sieve.Gate.duration p.vs.length
def answer := Sieve.Gate.value p.vs p.sample

theorem terminal : run p.base p.commit 0=(!p.answer) := by
  rw [commit,run_add,p.admitted.1.read p.room,p.admitted.2];rfl

theorem mounted : run p.physical p.commit (-p.site)=(!p.answer) := by
  rw [physical,Fir.view_run,Fir.view,show p.site+ -p.site=0 by omega,p.terminal]

theorem commit_changed : Mirror.Report (Alder.change p.physical p.commit (-p.site))
    p.date (!p.answer) := by
  have l : p.date=p.commit+12965 := by unfold date commit Sieve.Gate.date;omega
  have f : Elm.Loaded menu 0 0 (run p.base p.commit) := by
    rw [commit,run_add];exact p.admitted.1.western p.room
  have g : Elm.Loaded menu 0 0 (Mast.flip (run p.base p.commit) 0) := by
    intro i hi
    rw [Mast.flip,if_neg (by omega)]
    exact f _ hi
  have z := g.deliver
  have r (b : Bool) : (menu 0).use b=(!b) := by cases b <;> rfl
  rw [r,Mast.flip,if_pos rfl,Bool.not_not,p.terminal] at z
  have e : Elm.Output (Alder.change p.base p.commit 0) p.date (!p.answer) := by
    rw [Elm.Output,l,Alder.change,if_neg (by omega),Nat.add_sub_cancel_left]
    exact z
  have a : Alder.change p.physical p.commit (-p.site)=
      Elm.look (Alder.change p.base p.commit 0) p.date := by
    funext i
    rw [physical,show -p.site= -p.site+0 by omega,Mirror.changed]
    rfl
  rw [a]
  exact Mirror.report p.interval.2.2 (p.output.modified e (by omega) (by decide))

end Rule30.ForwardLoom.Toll.Port

namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)

def commit (d : Nat) := clock d+Sieve.Gate.duration (order d)
def receiver (d : Nat) := -Elm.site (date d)
def changed (d : Nat) (u v : Bits) := Alder.change (code.row (raw d u v)) (commit d) (receiver d)

variable {d : Nat} {u v : Bits} (h : Fits d u v)

theorem atCommit : (plan h).commit=commit d := by
  rw [Toll.Port.commit,atJoin,show (plan h).vs=Mirror.masks u v from rfl,counts h]
  rfl

theorem atAnswer : (plan h).answer=choice u v := by
  rw [Toll.Port.answer,sample]
  exact result h

theorem atReceiver : -(plan h).site=receiver d := by
  rw [Toll.Port.site,atDate]
  rfl

include h

theorem receive : run (code.row (raw d u v)) (commit d) (receiver d)=(!choice u v) := by
  rw [row h,←atCommit h,←atReceiver h,←atAnswer h]
  exact (plan h).mounted

theorem invert : Mirror.Report (changed d u v) (date d) (!choice u v) := by
  rw [changed,row h,←atCommit h,←atReceiver h,←atAnswer h,←atDate h]
  exact (plan h).commit_changed

theorem reverse : Elm.alarm (changed d u v) ↔ ¬Reaches (beginAt d u v) := by
  rw [(invert h).1.1,source h,choice,Bool.not_eq_true',decide_eq_false_iff_not]

theorem before : stamp (raw d u v) (index d)<clock d ∧ clock d<commit d ∧
    commit d<Elm.date (date d)-40 := by
  rw [stamp,(real h).2]
  refine ⟨early h _,?_⟩
  unfold commit Sieve.Gate.duration Elm.date date Sieve.Gate.date
  unfold Sieve.Gate.duration
  omega

end Rule30.ForwardLoom.Median
