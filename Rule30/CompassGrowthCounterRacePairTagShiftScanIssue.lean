import Rule30.CompassGrowthCounterRacePairTagShiftScanResult

/-!
Before the next command, the entire queue is already readable
on the row carrying the output of the phase-1 instruction.
The common pair count is spatial. The additional zero is
literally selected by site 11. A change of that single cell
does not change any sample used for the pair count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
open Queue.Flare (bit)

def position (j : Nat) := 22*j+2
def issueRow (n j : Nat) := run (board.row (finite n)) (position j)
def endTest (z : Row) (i : Nat) := z (12+↑i) != bit (12+(12+↑i))
def countAt (z : Row) (r : Nat) := (seek (endTest z) r).map fun i => (4+i)/11

def written (z : Row) (r : Nat) : Option Tape :=
  (countAt z r).map fun a => if z 11 then turn a else full a

def Shows (z : Row) (w : Tape) :=
  (∃r,written z r=some w) ∧ ∀r,written z r=none ∨ written z r=some w

variable {n j k i r : Nat} {w : Tape} {z : Row}

theorem sufficient (h : written z r=some w) : Shows z w := by
  refine ⟨⟨r,h⟩,fun m => ?_⟩
  unfold written countAt at h ⊢
  cases p : seek (endTest z) m with
  | none => exact .inl rfl
  | some i =>
    right
    cases e : seek (endTest z) r with
    | none => rw [e] at h;contradiction
    | some j =>
      have f : i=j := by
        rcases Nat.le_total m r with l|l
        · exact Option.some.inj ((stays p l).symm.trans e)
        exact Option.some.inj (p.symm.trans (stays e l))
      rw [f,←e]
      exact h

theorem issue_time (n j : Nat) : issueRow n j=run (dry n) (issue (2*j)) := by
  rw [issueRow,prepared_dry,←run_add,
    show 97+position j=issue (2*j) by unfold issue slot position;omega]

theorem count_pairs (h : j<2*block n) :
    ∃r,countAt (issueRow n j) r=some (2*block n-j) := by
  let t := issue (2*j)
  have m : edge n t=11*↑(2*block n-j:Nat)+8 := by
    unfold t edge issue head amount slot
    unfold block at *
    omega
  have p (u : Nat) : endTest (issueRow n j) u=
      (run (dry n) t (12+↑u) != run ether t (12+↑u)) := by
    rw [endTest,issue_time,periodic,Queue.Flare.same (i:=12+39*↑t+(12+↑u))
      (j:=12+(12+↑u)) (by unfold t issue slot;omega)]
  obtain ⟨i,a,b,e⟩ := edge_difference n t
  obtain ⟨u,rfl⟩ := Int.le.dest (show 12≤i by omega)
  have q : endTest (issueRow n j) u=true := by rw [p];exact bne_iff_ne.mpr e
  obtain ⟨v,l,g,o⟩ := previous q
  have d : edge n t≤12+↑v := by
    apply Int.le_of_not_gt
    intro f
    have a : run (dry n) t (12+↑v)=run ether t (12+↑v) := before _ _ f
    rw [p,a] at g;simp at g
  refine ⟨u+1,?_⟩
  rw [countAt,o]
  simp only [Option.map,Option.some.injEq]
  omega

theorem unchanged (z : Row) (a : Bool) (r : Nat) :
    countAt (Growth.replace z 11 a) r=countAt z r := by
  have e : endTest (Growth.replace z 11 a)=endTest z := by
    funext i
    rw [endTest,endTest,Growth.replace,if_neg (by omega)]
  rw [countAt,countAt,e]

theorem output (h : j<2*block n) :
    let u := issueRow n j
    let v := Growth.replace u 11 true
    let a := 2*block n-j
    Shows u (full a) ∧ Shows v (turn a) ∧
    (∀r,countAt u r=countAt v r) ∧
    (source (finite n) (4*j+2)).tape=full a := by
  obtain ⟨r,f⟩ := count_pairs h
  have low : issueRow n j 11=false := by
    rw [issue_time];exact (shut (by omega : 2*j+2≤4*block n)).1
  dsimp only
  refine ⟨sufficient (r:=r) ?_,sufficient (r:=r) ?_,fun r => (unchanged _ _ _).symm,?_⟩
  · rw [written,f];simp [low]
  · rw [written,unchanged,f];simp [Growth.replace]
  rw [pending_plain h];rfl

theorem switched (h : k≤n) :
    let t := opening k
    let a := run (board.row (finite n)) t
    let v := run (board.row (extra n k)) t
    let m := 4*block k+2
    Shows a (source (finite n) m).tape ∧ Shows v (source (extra n k) m).tape ∧
    (∀r,countAt a r=countAt v r) ∧
    Shows (Growth.replace v 11 false) (source (finite n) m).tape ∧
    Shows (Growth.replace a 11 true) (source (extra n k) m).tape := by
  obtain ⟨u,v,g,_⟩ := output (j:=block k) (n:=n) (by unfold block;omega)
  obtain ⟨_,_,_,p,q,_⟩ := controlled h
  obtain ⟨a,b⟩ := pending h
  dsimp only [issueRow,position] at u v g
  dsimp only [opening] at p q
  dsimp only [opening]
  rw [a,b,q,p]
  rw [p] at v g
  exact ⟨u,v,g,u,v⟩

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
