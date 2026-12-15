import Rule30.DoubleTapePentRewriteReport

/-!
An effective finite patch, with fixed exterior, for rewrite programs.
Editing exactly the remote command gives the complementary branch and
makes no other detector hits at any time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Report
open Ruler Routing.Op
set_option Elab.async false

def date (ps : List Pass) := duration ps+6566
def erase (ps : List Pass) := date ps+404*24

theorem terminal (ps : List Pass) (q : State) :
    let y := run (install ps q) (erase ps)
    Three.Down y Three.Finish.last ∧ ∃ s, Three.Mode y s := by
  obtain ⟨a,b⟩ := (start ps q).last
  obtain ⟨u,v⟩ := Pent.Report.finish (p:=fun _ => Pent.Report.closing) (n:=0) a b
  dsimp only
  rw [erase,date,run_add,run_add]
  exact Three.Finish.consume (s:=Three.Safe.word) (n:=24) (i:=0) u v

theorem blank (ps : List Pass) (q : State) {j : Int} (hi : 44≤j) : install ps q j=false := by
  rw [install,if_neg (by omega),Pent.blank _ _ hi]

def encoder (p : List Bool → List Pass) (q : List Bool → State) :=
  Seal.encode 44 (fun w => install (p w) (q w)) (fun w => erase (p w))

theorem physical (p : List Bool → List Pass) (q : List Bool → State)
    (w : List Bool) : (encoder p q).row w=install (p w) (q w) :=
  Seal.physical w (fun _ => blank _ _) (terminal _ _)

theorem output (p : List Bool → List Pass) (q : List Bool → State)
    (w : List Bool) (h : fits (p w)) (t : Nat) :
    alarm.fires (run ((encoder p q).row w) t) ↔ t=date (p w) ∧ result (p w) (q w)=0 := by
  rw [physical]
  exact pulse _ _ h _

theorem hit {ps : List Pass} {p : Pass} {z : Row} {b : Bool}
    (r : p.Trace z (path ps) b) (h : fits ps) (l : p.period≤9292) (t : Nat) :
    alarm.fires (run z t) ↔ t=p.period-p.date+date ps ∧ result ps (p.output b)=0 := by
  have a : Ready ps (run z (p.period-p.date)) (p.output b) := ⟨r.lower,r.phase⟩
  by_cases k : p.period-p.date≤t
  · have e := a.report h (t-(p.period-p.date))
    rw [←run_add,Nat.add_sub_of_le k] at e
    unfold date
    exact e.trans (and_congr_left' (by omega))
  have u := r.lower
  rw [show p.period-p.date=t+(p.period-p.date-t) by omega,run_add] at u
  exact iff_of_false (away u h (by omega)) (by omega)

theorem edited (us : List Pass) (p : Pass) (ps : List Pass) (q : State)
    (h : fits (p::ps)) (t : Nat) :
    let x := run (install (us++p::ps) q) (duration us)
    let b := !(p.digit ^^ active (result us q))
    alarm.fires (run (p.change x) t) ↔ t=p.period-p.date+date ps ∧ result ps (p.output b)=0 := by
  have a := Ready.advance (us:=us) (ps:=p::ps) (start _ q)
  exact hit (Pass.switched (p:=p) (y:=path ps) a.1 (signal a.2))
    (fun u k => h u (List.mem_cons_of_mem _ k)) (h _ List.mem_cons_self).2 t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Report
