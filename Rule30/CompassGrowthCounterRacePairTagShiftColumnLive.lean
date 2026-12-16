import Rule30.CompassGrowthCounterRacePairTagShiftColumnTurn

/-!
Instantiate the transition grammar on the marked input, the
one-site change after a phase-0 write and the two-copy admission
at a second command. Include all intermediate rows and all future
ticks in the single-column clock and quietness guarantees.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Guard (splice)
open Scan.Early (admit current resultRow)

def reference : Way → Row
  | .one => Scan.Early.raised ether
  | .zero => stopRow
  | .marker => stopRow

def admitRun (n i : Nat) :=
  splice (run (dry n)) (slot i+1) (admit (current n i))

variable {n i j k t u T : Nat} {w : Way} {z : Row}

theorem first_three (h : ∀q≤10,z q=reference w q) (l : u<3) :
    run z u 8=afterTurn w u := by
  have a : run z u 8=run (reference w) u 8 :=
    light_cone (fun q _ b => h _ (by omega))
  rw [a]
  rcases show u=0 ∨ u=1 ∨ u=2 by omega with rfl|rfl|rfl <;> cases w <;> decide +kernel

theorem marker (h : k≤n) : Switches (line (wet n k)) (change (k+1)) .marker := by
  have g : k+1<amount n := by unfold amount;omega
  have p : change (k+1)%11=0 := by unfold change;omega
  refine ⟨p,?_,?_,?_⟩
  · intro t l
    let d := change (k+1)-t
    by_cases b : d≤3
    · have m : 0<d := by unfold d;omega
      rw [line,column,wet,beneath g (by omega) (by decide)]
      have a := Race.trace (k+1) (d:=d) (t:=t) (by omega) (by unfold d;omega)
        (9-d) (by omega)
      rw [show (17:Int)-↑d-↑(9-d:Nat)=8 by omega] at a
      rw [a]
      exact (by decide +kernel : ∀r : Fin 4,0<r.val →
        cell r.val (9-r.val)=beforeTurn .marker r.val) ⟨d,by omega⟩ m
    have e : line (wet n k) t=line (dry n) t :=
      above _ _ _ (by unfold right;unfold d at b;omega)
    rw [e,start_bit (by unfold Scan.Early.endAt;unfold change at l;omega),
      prior_bit p (by omega),beforeTurn,if_neg b]
  · intro u l
    rw [line,column,run_add]
    apply first_three _ l
    intro q b
    rw [wet,beneath g (Nat.le_refl _) (by omega),(under _).1];rfl
  intro u l
  rw [line,column,run_add]
  exact invariant (secure (armed g) u) l (by omega)

theorem zero (l : j<2*block n) :
    Switches (column (add n j)) (issue (2*j)) .zero := by
  have p : issue (2*j)%11=0 := by unfold issue slot;omega
  have b : 2*j<4*block n := by omega
  refine ⟨p,?_,?_,?_⟩
  · intro t a
    rw [column,add,splice,if_pos a]
    change line (dry n) t=_
    rw [start_bit (by
      unfold issue slot at a;unfold block at l;unfold Scan.Early.endAt amount;omega),
      prior_bit p (by omega)];rfl
  · intro u a
    rw [column,add_after _ _ (by omega),Nat.add_sub_cancel_left]
    apply first_three _ a
    intro q d
    rw [pressed,Growth.replace,if_neg (by omega),Scan.Early.issue_base b _ (by omega),
      reference,stopRow,Growth.replace,if_neg (by omega)]
  intro u a
  rw [column,add_after _ _ (by omega),Nat.add_sub_cancel_left]
  exact invariant (secure (shut (by omega : 2*j+2≤4*block n)).2 u) a (by omega)

theorem one (l : i<4*block n) :
    Switches (column (admitRun n i)) (issue i) .one := by
  have p : issue i%11=0 := by unfold issue slot;omega
  have b (m : Nat) : admitRun n i (issue i+m)=run (admit (current n i)) (1+m) := by
    rw [admitRun,splice,if_neg (by unfold issue;omega),
      show issue i+m-(slot i+1)=1+m by unfold issue;omega]
  refine ⟨p,?_,?_,?_⟩
  · intro t a
    by_cases d : t=slot i+1
    · rw [column,d,admitRun,splice,if_neg (by omega),Nat.sub_self,run,beforeTurn,
        if_pos (by unfold issue;omega)]
      rfl
    rw [column,admitRun,splice,if_pos (by unfold issue at a;omega)]
    change line (dry n) t=_
    rw [start_bit (by
      unfold issue slot at a;unfold block at l;unfold Scan.Early.endAt amount;omega),
      prior_bit p (by omega),beforeTurn,if_neg (by unfold issue;omega)]
  · intro u a
    rw [column,b u,run_add,run,run,Scan.Early.propagate l]
    apply first_three _ a
    intro q d
    rw [reference,Scan.Early.raised,Scan.Early.raised,Growth.replace,Growth.replace,Growth.replace,Growth.replace,
      resultRow,Scan.Early.issue_base l _ (by omega)]
  intro u a
  rw [column,b u]
  exact invariant (Scan.Early.persistent l u) a (by omega)

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
