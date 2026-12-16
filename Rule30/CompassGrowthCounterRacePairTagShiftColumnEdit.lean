import Rule30.CompassGrowthCounterRacePairTagShiftColumnCross

/-!
Read a suffix after an admission at any permitted pop. No switch
is needed in the observer. The original eleven samples continue
to identify every opening, with the new ordinary head at each.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Scan.Early (inserted laterDate)

def zeroLine (n j : Nat) := warmed (add n j)
def oneLine (n i : Nat) := warmed (admitRun n i)

variable {n j i t T : Nat} {r : Nat → Row} {w : Way}

theorem along (a : Switches (column r) T w) :
    (∀t,gate (warmed r) t=order t) ∧ quiet (warmed r) := by
  have e (t : Nat) :
      gate (warmed r) t=gate (column r) (93+t) ∧ four (warmed r) t=four (column r) (93+t) :=
    translate (u:=93) (fun _ => rfl) _
  exact ⟨fun t => ((e t).1.trans (a.clock _).1).trans (regular_order t),
    fun t => (e t).2.trans (a.silent _)⟩

theorem central (r : Nat → Row) (i : Nat) :
    headBit (warmed r) (elapsed i)=read (r (date i)) := by
  rw [head_at,warmed,column,show 93+(elapsed i+4)=date i by rw [←time];omega]
  rfl

theorem zero_edit (l : j<2*block n) :
    let f := zeroLine n j
    let c := cfg 2 (turn (2*block n-j))
    (∀t,gate f t=order t) ∧ quiet f ∧
    (∀i<4*j+2,headBit f (elapsed i)=headBit (signal (finite n)) (elapsed i)) ∧
    ∀d,
      (after c (2*d)).tape.head?=some (headBit f (elapsed (4*j+2+2*d))) ∧
      (after c (2*d+1)).tape.head?=some (headBit f (elapsed (4*j+2+2*d+1))) := by
  have a := along (zero l)
  refine ⟨a.1,a.2,?_,?_⟩
  · intro i h
    rw [zeroLine,central,add,Guard.splice,if_pos (by unfold date issue slot;omega),
      head_at,signal,warm_dry,line,column,←run_add,
      show 93+(elapsed i+4)=date i by rw [←time];omega]
    rfl
  intro d
  rw [zeroLine,central,central,
    show date (4*j+2+2*d)=slot (2*j+1+d) by unfold date slot;omega,
    show date (4*j+2+2*d+1)=slot (2*j+1+d)+1 by unfold date slot;omega]
  exact continued l d

theorem one_edit (l : i<4*block n) :
    let f := oneLine n i
    (∀t,gate f t=order t) ∧ quiet f ∧
    (∀j<2*i+1,headBit f (elapsed j)=headBit (signal (finite n)) (elapsed j)) ∧
    ∀j,(after (inserted n i) j).tape.head?=some (headBit f (elapsed (2*i+1+j))) := by
  have a := along (one l)
  refine ⟨a.1,a.2,?_,?_⟩
  · intro j h
    rw [oneLine,central,admitRun,Guard.splice,if_pos (by unfold date slot;omega),
      head_at,signal,warm_dry,line,column,←run_add,
      show 93+(elapsed j+4)=date j by rw [←time];omega]
    rfl
  intro j
  have p : date (2*i+1+j)=slot i+1+laterDate j := by
    cases j with
    | zero => rw [laterDate,Nat.add_zero,Nat.add_zero,date_odd]
    | succ j => rw [laterDate];unfold date elapsed slot;omega
  rw [oneLine,central,admitRun,Guard.splice,p,if_neg (by omega),Nat.add_sub_cancel_left]
  exact Scan.Early.observed l j

theorem exchanged (h : i≤n) :
    let z := run (install.row (finite n)) (changeTick i)
    let v := run (install.row (extra n i)) (changeTick i)
    z 11=false ∧ v 11=true ∧ (∀q,q≠11 → z q=v q) ∧
    Growth.replace z 11 true=v ∧ Growth.replace v 11 false=z ∧
    quiet (highLine n i) ∧ first (lowLine n i) (close n+7) ∧
    (∀t,receive (highLine n i) t=
      (if t<opening i then expected (finite n) t else expected (extra n i) t)) ∧
    ∀t≤close n,receive (lowLine n i) t=
      (if t<opening i then expected (extra n i) t else expected (finite n) t) := by
  dsimp only
  rw [warm_dry,warm_wet h,←run_add,←run_add,(switch_date i).2]
  obtain ⟨a,b,c,d,e⟩ := handoff h
  exact ⟨a,b,c,d,e,high_silent h,low_first h,high_trace h,fun _ l => low_trace h l⟩

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
