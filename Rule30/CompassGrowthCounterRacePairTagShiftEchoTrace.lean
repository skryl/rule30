import Rule30.CompassGrowthCounterRacePairTagShiftEchoIntake

/-!
All six commands in a group agree with consecutive ordinary
source transitions. This includes groups straddling the leading
zero on the marked branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo

def want (c m : Nat) (b : Bool) (v : Stream) (g : Nat) :=
  if g<2*c then
    if g%2=0 then initialLeft m v (g/2) else initialRight c m (g/2)
  else showWord b (letter c m v (g-2*c))

variable {n m c g i : Nat} {b : Bool} {v : Stream}

theorem front (c m : Nat) (v : Stream) (i : Nat) (b : Bool) (w : Tape) :
    pack b (letter c m v i++w)=showWord b (letter c m v i)++pack b w := by
  unfold letter
  repeat' split
  all_goals cases b <;> rfl

theorem six (c m : Nat) (b : Bool) (v : Stream) (g : Nat) :
    (want c m b v g).length=6 := by
  unfold want initialLeft initialRight letter
  repeat' split
  all_goals cases b <;> rfl

theorem ahead (a : room n m c) (v : Stream) (l : openGroup c m b g) :
    ∃w,state c m b v g=cfg g (want c m b v g++w) := by
  rw [want]
  split
  · rename_i p
    let j := g/2
    have u : j<c := by unfold j;omega
    split
    · rw [show g=2*j by unfold j;omega,before a _ _ (by omega),start_pair u,
        show 2*j/2=j by omega]
      exact ⟨_,rfl⟩
    rw [show g=2*j+1 by unfold j;omega,
      middle u m b v (before a b v (Nat.le_of_lt u)),show (2*j+1)/2=j by omega]
    exact ⟨_,rfl⟩
  rename_i p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  unfold openGroup finalGroup at l
  obtain ⟨w,e⟩ := post (i:=i) a v (l.imp_right (by unfold limit;omega))
  rw [e,front,Nat.add_sub_cancel_left]
  exact ⟨_,rfl⟩

theorem ordinary (a : room n m c) (v : Stream) (l : openGroup c m b g) (d : i<6) :
    (source (input c m b v) (6*g+i)).tape.head?=(want c m b v g)[i]? := by
  obtain ⟨w,h⟩ := ahead a v l
  rw [state,source] at h
  rw [source,plus,h]
  exact readBit _ _ _ (by rw [six];exact d)

theorem nonempty (a : room n m c) (v : Stream) (l : openGroup c m b g) (d : i<6) :
    ¬CTS.halted (source (input c m b v) (6*g+i)) := by
  intro h
  have f := ordinary a v l d
  rw [h,List.head?_nil,List.getElem?_eq_getElem (by rw [six];exact d)] at f
  contradiction

theorem halts (a : room n m c) (b : Bool) (v : Stream) :
    Halts CTS.next CTS.halted (CTS.initial program (input c m b v)) ↔ b=false := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : b=true
    · have f := nonempty (b:=b) (g:=i/6) (i:=i%6) a v (.inl e) (by omega)
      rw [show 6*(i/6)+i%6=i by omega] at f
      exact (f h).elim
    exact Bool.eq_false_iff.mpr e
  intro e
  subst b
  refine ⟨6*finalGroup m c,?_⟩
  change (state c m false v (finalGroup m c)).tape=[]
  rw [empty a];rfl

theorem verdict (a : room n m c) (b : Bool) (v : Stream) :
    Halts CTS.next CTS.halted (CTS.initial program (input c m b v)) ↔
      Column.sounds (Column.line (board n m c b v)) := by
  rw [halts a]
  cases b with
  | false => exact iff_of_true rfl ⟨_,(alarms a v).2.1⟩
  | true =>
    refine iff_of_false (by decide) ?_
    rintro ⟨t,g⟩
    rw [(silent a _ t).2] at g
    contradiction

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
