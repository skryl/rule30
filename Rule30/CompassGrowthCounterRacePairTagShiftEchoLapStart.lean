import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapPropagation

/-!
The first and all later writers have the same explicit ancestry.
For either initial choice the marked first writer is the high
at position zero or two in the chosen initial appendant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def firstWrite (j : Nat) (x : Bool) := 12*j+(if x then 5 else 4)
def firstDelay (c : Nat) (x : Bool) := 12*c-4+x.toNat

variable {n m c j : Nat} {v : Stream}

theorem initial_width (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    (initial m b v i k).length=12*k+b.toNat := by
  induction k generalizing i with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [initial,List.length_append,List.length_append,ih,
      show (initialRight m i).length=6 by unfold initialRight;split <;> rfl,
      show (initialLeft m v i).length=6 by unfold initialLeft;split <;> rfl]
    omega

theorem first_size (a : room n (m+1) c) (l : j≤m) (v : Stream) :
    let x := v j
    let s := source (input c m true v) (firstWrite j x)
    s.tape.tail.length+(if x then 2 else 0)=firstDelay c x := by
  have p : j<c := by unfold room at a;omega
  have f := before (m:=m) true v (Nat.le_of_lt p)
  rw [state,source] at f
  dsimp only
  rw [firstWrite,show 12*j=6*(2*j) by omega,source,plus,f,start_pair p,initialLeft,if_pos l]
  let w := initialRight m j++(initial m true v (j+1) (c-(j+1))++past c m true v j)
  have h : w.length=12*c-5 := by
    rw [show w=initialRight m j++(initial m true v (j+1) (c-(j+1))++past c m true v j)
      from rfl,List.length_append,List.length_append,past,series_width,initial_width,
      initialRight,if_pos l,show A.length=6 from rfl]
    simp;omega
  cases v j
  · change (false::w).length+0=12*c-4+0
    rw [List.length_cons];omega
  change w.length+2=12*c-4+1
  omega

theorem first_link (a : room n (m+1) c) (l : j≤m) (v : Stream) :
    let x := v j
    let w := input c m true v
    let s := source w (firstWrite j x)
    let r := source w (writeIndex c j 1 x)
    writes s (U x++P) ∧ writes r (U x) ∧
      (CTS.next s).tape[firstDelay c x]?=some true ∧
      r=after (CTS.next s) (firstDelay c x) := by
  dsimp only
  have p : writes (source (input c m true v) (firstWrite j (v j))) (U (v j)++P) :=
    written a true v l
  have q := first_size a l v
  dsimp only at q
  refine ⟨p,(renews a l v 0).1,?_,?_⟩
  · rw [p.2.2,List.getElem?_append_right (by omega),
      show firstDelay c (v j)-(source (input c m true v) (firstWrite j (v j))).tape.tail.length=
        (if v j then 2 else 0) by omega]
    cases v j <;> rfl
  have f : writeIndex c j 1 (v j)=firstWrite j (v j)+1+firstDelay c (v j) := by
    unfold room at a
    cases v j <;> simp [writeIndex,group,firstWrite,firstDelay] <;> omega
  rw [f,source,plus,plus];rfl

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
