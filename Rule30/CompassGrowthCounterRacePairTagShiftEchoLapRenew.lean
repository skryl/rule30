import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapTrace

/-!
The next writer is literally a child of the previous one.
Immediately after every marked choice, the high in its
appendant is exactly 12c−1 positions behind the head. After
that many more ordinary pops it makes the next decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def group (c j k : Nat) := 2*c*k+2*j
def writeIndex (c j k : Nat) (x : Bool) :=
  6*group c j k+((if x then 2 else 0)+1)

variable {n m c j k g i : Nat} {v : Stream}

theorem series_width (c m : Nat) (b : Bool) (v : Stream) (i k : Nat) :
    (series c m b v i k).length=6*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have e : (letter c m b v i).length=6 := by
      unfold letter
      repeat' split
      all_goals rfl
    rw [series,List.length_append,ih,e]
    omega

theorem symbol_return (a : room n (m+1) c) (l : j≤m) (v : Stream) (k : Nat) :
    letter c m true v (group c j k)=U (v j) := by
  have p : j<c := by unfold room at a;omega
  have g : group c j k=2*(c*k)+2*j := by rw [group,Nat.mul_assoc]
  rw [letter,g,if_pos (by omega),symbol,if_pos rfl,
    show (2*(c*k)+2*j)/2=c*k+j by omega,Nat.add_comm,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt p,if_pos l]

theorem round (a : room n (m+1) c) (l : j≤m) (v : Stream) (k : Nat) :
    ∃w,w.length=12*c-6 ∧
      state c m true v (group c j (k+1))=cfg (group c j (k+1)) (pack true (U (v j)++w)) := by
  have p : 0<2*c := by unfold room at a;omega
  have f : group c j (k+1)=2*c+group c j k := by unfold group;rw [Nat.mul_succ];omega
  rw [f,intake a v (.inl rfl),remaining,if_pos rfl]
  let w := series c m true v (group c j k+1) (2*c-1)
  refine ⟨w,by unfold w;rw [series_width];omega,?_⟩
  have u : series c m true v (group c j k) (2*c)=U (v j)++w := by
    conv => lhs;arg 6;rw [show 2*c=2*c-1+1 by omega]
    rw [series,symbol_return a l]
  rw [u]

theorem renews (a : room n (m+1) c) (l : j≤m) (v : Stream) (k : Nat) :
    let x := v j
    let s := source (input c m true v) (writeIndex c j (k+1) x)
    writes s (U x) ∧ s.tape.tail.length+(if x then 2 else 0)=12*c-1 := by
  dsimp only
  obtain ⟨w,h,e⟩ := round a l v k
  have p : (group c j (k+1))%2=0 := by unfold group;rw [Nat.mul_assoc];omega
  rw [state,source] at e
  rw [writeIndex,source,plus,e]
  refine ⟨add_second p true _ _,?_⟩
  have f : 0<c := by unfold room at a;omega
  cases v j
  · change (false::false::false::false::false::w).length+0=12*c-1
    simp;omega
  change (false::false::false::w).length+2=12*c-1
  simp;omega

theorem lineage (a : room n (m+1) c) (l : j≤m) (v : Stream) (k : Nat) :
    let x := v j
    let w := input c m true v
    let s := source w (writeIndex c j (k+1) x)
    let r := source w (writeIndex c j (k+2) x)
    writes s (U x) ∧ writes r (U x) ∧
      (CTS.next s).tape[12*c-1]?=some true ∧
      r=after (CTS.next s) (12*c-1) := by
  dsimp only
  obtain ⟨p,q⟩ := renews a l v k
  have h : 0<c := by unfold room at a;omega
  refine ⟨p,(renews a l v (k+1)).1,?_,?_⟩
  · rw [p.2.2,List.getElem?_append_right (by omega),
      show 12*c-1-(source (input c m true v) (writeIndex c j (k+1) (v j))).tape.tail.length=
        (if v j then 2 else 0) by omega]
    cases v j <;> rfl
  have f : writeIndex c j (k+2) (v j)=writeIndex c j (k+1) (v j)+1+(12*c-1) := by
    unfold writeIndex group
    rw [Nat.mul_succ _ (k+1)]
    omega
  rw [f,source,plus,plus];rfl

theorem payload_head (a : room n (m+1) c) (l : j≤m) (v : Stream) (k : Nat) :
    (source (input c m true v) (6*group c j (k+1)+3)).tape.head?=some (v j) := by
  obtain ⟨w,_,e⟩ := round a l v k
  rw [state,source] at e
  rw [source,plus,e]
  cases v j <;> rfl

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
