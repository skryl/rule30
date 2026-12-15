import Rule30.CompassBellCrestGridTiming

/-!
At every live visit to phase 15, the site immediately to the
left of the detector is the literal tape head. A zero-length
queue would be read as zero. All comparisons use the same site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
open Watched.Control.Seven (wall)
open Watched.Control.Seven.Edge (Closed)

variable {a : Input} {i j t : Nat}

theorem ahead (g : 0<j) (l : j<a.checkAt) : a.scene j (-1)=false := by
  have := a.bounded
  have := enough a.h a.m
  have := enough a.h a.n
  rw [scene,time,if_neg (by omega),if_pos l,row,board,
    controls (opening a.h a.m) (fun i b => (arrival a.h a.m).2 i (by omega)) (by omega),
    wall,show (7*j+2)%7=2 by omega]
  decide

theorem received (a : Input) (p : a.hit) : a.scene a.checkAt (-1)=true := by
  rw [scene,timeAt,row,board,controls (opening a.h a.m) (arrival a.h a.m).2
    (by unfold deadline distance;unfold hit at p;omega),
    wall,show deadline a.h a.m%7=0 by unfold deadline;omega]
  decide

theorem declined (p : ¬a.hit) (l : a.checkAt≤j) : a.scene j (-1)=false := by
  have e : deadline a.h a.n≤a.time j := by
    have := a.bounded
    rw [time,if_neg (by omega),if_neg (by omega)]
    unfold deadline distance
    unfold hit at p;omega
  exact closed a.h a.m a.n _ (Nat.le_of_not_gt p) e 1

theorem contact (e : a.Ready j) (g : 0<j) :
    a.scene j (-1)=true ↔ target.marked (a.atStep j) := by
  rw [test e]
  by_cases q : j<a.checkAt
  · rw [ahead g q]
    exact iff_of_false Bool.false_ne_true (fun u => by omega)
  by_cases p : a.hit
  · have y := early e p
    rw [show j=a.checkAt by omega,received a p]
    exact iff_of_true rfl ⟨rfl,p⟩
  rw [declined p (by omega)]
  exact iff_of_false Bool.false_ne_true (fun u => p u.2)

theorem head (e : a.Ready j) (q : (a.atStep j).phase=target.mark) :
    a.scene j (-1)=(a.atStep j).tape.head?.getD false := by
  have g : 0<j := by
    by_cases h : j=0
    · subst j
      have u : start=target.mark := q
      revert u;decide
    omega
  have b := contact e g
  rw [Plan.Target.marked,and_iff_right q] at b
  generalize a.scene j (-1)=x at *
  generalize (a.atStep j).tape.head?=z at *
  rcases z with _|(_|_) <;> cases x <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
