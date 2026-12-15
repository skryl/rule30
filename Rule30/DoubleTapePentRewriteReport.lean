import Rule30.DoubleTapePentRewriteChain
import Rule30.DoubleTapePentReportCode

/-!
The blank space between the moving inputs excludes an early terminal
report. One closing map then projects any final phase to the fixed
trit detector. No extra delimiters separate the rewrites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Report
open Ruler Routing.Op
set_option Elab.async false

abbrev alarm := Pent.Report.alarm
def path : List Pass → Row
  | [] => Pent.Report.closing.make Seal.stop
  | p::ps => p.make (path ps)

def install (ps : List Pass) (q : State) : Row := fun j =>
  if j< -2 then path ps (j+2) else Pent.select (seed 4) q j

def duration : List Pass → Nat
  | [] => 0
  | p::ps => p.period+duration ps

def result (ps : List Pass) (q : State) := ps.foldl (fun s p => p.next (active s)) q

def fits (ps : List Pass) := ∀ p∈ps, 142≤p.distance ∧ p.period≤9292
def Ready (ps : List Pass) (x : Row) (q : State) := Down x (path ps) ∧ Mode x q

variable {ps us : List Pass} {p : Pass} {x y : Row} {q : State} {t : Nat}

theorem start (ps : List Pass) (q : State) : Ready ps (install ps q) q := by
  refine ⟨?_,((seed_ready 4).select q).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,install,if_pos (by omega),show i+ -2+2=i by omega]

theorem Ready.trace (r : Ready (p::ps) x q) :
    p.Trace (run x p.date) (path ps) (p.digit ^^ active q) :=
  Pass.natural (p:=p) r.1 (signal r.2)

theorem Ready.next (r : Ready (p::ps) x q) :
    Ready ps (run x p.period) (p.next (active q)) :=
  Pass.send (p:=p) r.1 (signal r.2)

theorem Ready.advance (r : Ready (us++ps) x q) :
    Ready ps (run x (duration us)) (result us q) := by
  induction us generalizing x q with
  | nil => exact r
  | cons p us ih =>
    rw [duration,run_add]
    exact ih r.next

theorem Ready.last (r : Ready ps x q) : Ready [] (run x (duration ps)) (result ps q) :=
  Ready.advance (us:=ps) (by rw [List.append_nil];exact r)

private theorem quiet : Seal.Valid 0 := by decide +kernel

theorem gap_word (l : Down x (p.make y)) (h : 142≤p.distance) : Fits x (-287) 285 0 := by
  have a : Down x ((spacer p.distance).load
      (load p.digit (Two.Feedback.Control.Dense.load (codes false) (p.tail y)))) := l
  intro i hi
  rw [Nat.zero_testBit]
  exact gap a _ (by omega) (by omega)

theorem away (r : Down (run x t) (path ps)) (h : fits ps) (l : t≤9292) : ¬alarm.fires x := by
  intro f
  cases ps with
  | nil => exact Pent.Report.no_open (v:=Pent.Report.closing) (y:=Seal.stop) f r l
  | cons p ps =>
    exact Seal.away f (gap_word (p:=p) (y:=path ps) r (h _ List.mem_cons_self).1) quiet l

theorem Ready.report (r : Ready ps x q) (h : fits ps) (t : Nat) :
    alarm.fires (run x t) ↔ t=duration ps+6566 ∧ result ps q=0 := by
  induction ps generalizing x q t with
  | nil =>
    exact Pent.Report.final (p:=fun _ => Pent.Report.closing) (n:=0) r.1 r.2 t
  | cons p ps ih =>
    have short := (h p List.mem_cons_self).2
    have ok : fits ps := fun u a => h u (List.mem_cons_of_mem _ a)
    rw [duration]
    by_cases l : p.period≤t
    · have e := ih r.next ok (t-p.period)
      rw [←run_add,Nat.add_sub_of_le l] at e
      exact e.trans (and_congr_left' (by omega))
    have a := r.next.1
    rw [show p.period=t+(p.period-t) by omega,run_add] at a
    exact iff_of_false (away a ok (by omega)) (by omega)

theorem pulse (ps : List Pass) (q : State) (h : fits ps) (t : Nat) :
    alarm.fires (run (install ps q) t) ↔ t=duration ps+6566 ∧ result ps q=0 :=
  (start ps q).report h t

theorem trace (us : List Pass) (p : Pass) (ps : List Pass) (q : State) :
    let x := run (install (us++p::ps) q) (duration us)
    p.Trace (run x p.date) (path ps) (p.digit ^^ active (result us q)) :=
  (Ready.advance (us:=us) (ps:=p::ps) (start _ q)).trace

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Report
