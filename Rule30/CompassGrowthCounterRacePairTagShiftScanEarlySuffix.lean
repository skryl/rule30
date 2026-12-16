import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlyPulse

/-!
After admission at an odd command there is a shifted queue of
at least one pair. Its front two items continue to alternate
forever, on the original stationary clock, with no further edits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early
open Guard (splice)

def inserted (n i : Nat) :=
  cfg (phase (2*i+1)) (true::turn (left n (2*i+1)))

def laterDate : Nat → Nat
  | 0 => 0
  | j+1 => 10+elapsed j

def repairAt (n i : Nat) (t : Nat) :=
  splice (run (board.row (finite n))) (elapsed (2*i+1)) (admit (current n i)) t

variable {n i s j t : Nat} {z : Row}

theorem repaired (l : i<4*block n) (t : Nat) :
    pulse (repairAt n i t)=order t ∧ ¬alarm.fires (repairAt n i t) := by
  have a := (before_report (n:=n) (i:=2*i+1) (by omega)).2
  by_cases u : t<elapsed (2*i+1)
  · rw [repairAt,splice,if_pos u]
    exact ⟨(Shift.unshifted n).2.2.1 _ (by unfold report at a;unfold close;omega),
      (unmarked n).2 _ (by omega)⟩
  rw [repairAt,splice,if_neg u]
  refine ⟨?_,no_alarm l _⟩
  by_cases e : t=elapsed (2*i+1)
  · rw [e,Nat.sub_self,run,(change_two l).2.2.2.2.2.1,aligned_clock,if_neg (by omega)]
  obtain ⟨m,f⟩ := Nat.exists_eq_add_of_le (show 1≤t-elapsed (2*i+1) by omega)
  rw [f,kept_clock (persistent l m) (by omega)]
  unfold rhythm order
  unfold elapsed at f
  repeat' split
  all_goals omega

theorem one_more (l : i<4*block n) :
    let c := source (finite n) (2*i+1)
    let a := left n (2*i+1)
    c.tape=turn a ∧ inserted n i=cfg c.phase (true::c.tape) ∧
    (CTS.next c).tape=full a ∧
    (CTS.next (inserted n i)).tape=turn (a+1) := by
  have e : (source (finite n) (2*i+1)).tape=turn (left n (2*i+1)) := by
    rw [plain (by omega),prepend,if_neg (by omega)];rfl
  have f := (finite_exact (n:=n) (i:=2*i+1) (by omega)).clock
  dsimp only
  refine ⟨e,by rw [e,f];rfl,?_,?_⟩
  · rw [CTS.next,e];rfl
  have b : (phase (2*i+1)).val≠2 := by unfold phase;dsimp only;omega
  rw [inserted,CTS.next]
  change (turn (left n (2*i+1)) ++ program.rules (phase (2*i+1)))=_
  rw [show program.rules (phase (2*i+1))=[true,false] from if_neg b,turn,List.cons_append,append]
  rfl

theorem alternating (n i j : Nat) :
    let u := after (inserted n i) (2*j+1)
    let v := after (inserted n i) (2*j+2)
    u.tape.head?=some false ∧ v.tape.head?=some true := by
  let a := left n (2*i+1)
  have g : after (cfg 2 (turn (a+1))) 2=cfg 0 (turn (a+1)) := by
    have h := (loop a).2
    change after (cfg 0 (turn (a+1))) (2+2)=_ at h
    rw [plus,(loop a).1] at h
    exact h
  have e : CTS.next (inserted n i)=cfg 2 (turn (a+1)) ∨
      CTS.next (inserted n i)=cfg 0 (turn (a+1)) := by
    rcases show phase (2*i+1)=1 ∨ phase (2*i+1)=3 by
      rcases show (2*i+1)%4=1 ∨ (2*i+1)%4=3 by omega with h|h
      · exact .inl (Fin.ext h)
      exact .inr (Fin.ext h) with h|h
    · left
      rw [inserted,h]
      change cfg 2 (turn a ++ [true,false])=_
      rw [turn,List.cons_append,append];rfl
    right
    rw [inserted,h]
    have b : turn a ++ [true,false]=turn (a+1) := by rw [turn,List.cons_append,append];rfl
    change CTS.next (cfg 3 (true::turn a))=_
    simp [CTS.next,cfg,program]
    exact ⟨by decide,by rw [if_neg (by decide),b]⟩
  dsimp only
  rw [show 2*j+1=1+2*j by omega,show 2*j+2=1+(2*j+1) by omega,plus _ 1 _,plus _ 1 _]
  change (after (CTS.next (inserted n i)) _).tape.head?=_ ∧
    (after (CTS.next (inserted n i)) _).tape.head?=_
  rcases e with e|e
  · rw [e];exact rotated (by omega : 0<a+1) j
  rw [e,←g,←plus,←plus,show 2+2*j=2*(j+1) by omega,
    show 2+(2*j+1)=2*(j+1)+1 by omega]
  exact rotated (by omega : 0<a+1) (j+1)

theorem observed (l : i<4*block n) (j : Nat) :
    (after (inserted n i) j).tape.head?=
      some (read (run (admit (current n i)) (laterDate j))) := by
  cases j with
  | zero => rfl
  | succ j =>
    have h := persistent l (9+11*(j/2))
    rw [show (9+11*(j/2))%11=9 by omega] at h
    have a := held_loaded h
    have b := a.head
    have c := a.next.eight
    have y := alternating n i (j/2)
    dsimp only at y
    rw [laterDate,read]
    by_cases u : j%2=0
    · rw [show 10+elapsed j=1+(9+11*(j/2)) by unfold elapsed;omega,b]
      exact (show j+1=2*(j/2)+1 by omega) ▸ y.1
    rw [show 10+elapsed j=1+(9+11*(j/2))+1 by unfold elapsed;omega,run,c]
    exact (show j+1=2*(j/2)+2 by omega) ▸ y.2

theorem suffix (l : i<4*block n) :
    Track (inserted n i) (admit (current n i)) laterDate := by
  refine ⟨rfl,?_,fun j _ => observed l j,?_,fun _ _ _ => no_alarm l _⟩
  · intro j
    refine iff_of_false ?_ (no_alarm l _)
    intro h
    have e := observed l j
    rw [show (after (inserted n i) j).tape=[] from h] at e
    contradiction
  intro j _
  cases j with
  | zero => decide
  | succ j => rw [laterDate,laterDate];unfold elapsed;omega

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
