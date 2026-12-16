import Rule30.CompassGrowthCounterRacePairTagShiftPayloadIntake

/-!
A local substitution uses the clock polarity and two optional
bits. Compare its result to all six consecutive command heads,
including the shifted case in which the trailing zero of one
letter becomes the leading zero of the next group.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Tag

def view (tilt : Bool) (p q : Option Bool) :=
  match p with
  | some x => C x
  | none => showX tilt (q.getD false)

def wanted (n m : Nat) (b : Bool) (v : Stream) (g : Nat) :=
  view (tilted n m b (11*g)) (offer m v 0 g) (offer m v (2*count n m) g)

variable {n m j i g : Nat} {v : Stream} {b : Bool}

theorem six (b : Bool) (p q : Option Bool) : (view b p q).length=6 := by
  cases p
  · exact width _ _
  rfl

theorem wanted_pre (h : g<2*count n m) (b : Bool) (v : Stream) :
    wanted n m b v g=if g%2=0 then initialLetter m v (g/2) else A := by
  rw [wanted,tilted,decide_eq_false (by unfold gap;omega),Bool.and_false,offer,
    offer,if_neg (by omega : ¬(2*count n m≤g ∧ g≤2*count n m+2*m ∧
      (g-2*count n m)%2=0)),initialLetter]
  by_cases e : g%2=0
  · rw [if_pos e]
    by_cases l : g/2≤m
    · rw [if_pos l,if_pos (by omega),Nat.sub_zero];rfl
    rw [if_neg l,if_neg (by omega)];rfl
  rw [if_neg e,if_neg (by omega)];rfl

theorem wanted_post (a : room n m) (b : Bool) (v : Stream) (i : Nat) :
    wanted n m b v (2*count n m+i)=showX b (value m v i) := by
  have e := a.counts
  rw [wanted,tilted,decide_eq_true (by unfold gap;omega),Bool.and_true,offer,if_neg (by omega)]
  unfold view value
  have h : offer m v (2*count n m) (2*count n m+i)=offer m v 0 i := by
    rw [offer,offer,Nat.add_sub_cancel_left,Nat.sub_zero,Nat.zero_add]
    split <;> split <;> first | rfl | omega
  rw [h]

theorem ahead (a : room n m) (v : Stream) (l : openGroup n m b g) :
    ∃w,state n m b v g=cfg g (wanted n m b v g++w) := by
  by_cases p : g<2*count n m
  · rw [wanted_pre p]
    let j := g/2
    have u : j<count n m := by unfold j;omega
    split
    · rw [show g=2*j by unfold j;omega,before (by omega),split u,show 2*j/2=j by omega]
      exact ⟨_,rfl⟩
    rw [show g=2*j+1 by unfold j;omega,middle u]
    exact ⟨_,rfl⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  rw [wanted_post a]
  unfold openGroup finalGroup at l
  exact post a v (l.imp_right (by omega))

theorem ordinary (a : room n m) (v : Stream) (l : openGroup n m b g) (d : i<6) :
    (source (input n m b v) (6*g+i)).tape.head?=(wanted n m b v g)[i]? := by
  obtain ⟨w,h⟩ := ahead a v l
  rw [state,source] at h
  rw [source,plus,h]
  exact readBit _ _ _ (by rw [wanted,six];exact d)

theorem nonempty (a : room n m) (v : Stream) (l : openGroup n m b g) (d : i<6) :
    ¬CTS.halted (source (input n m b v) (6*g+i)) := by
  intro h
  have f := ordinary a v l d
  rw [h,List.head?_nil,List.getElem?_eq_getElem (by rw [wanted,six];exact d)] at f
  contradiction

theorem halts (a : room n m) (b : Bool) (v : Stream) :
    Halts CTS.next CTS.halted (CTS.initial program (input n m b v)) ↔ b=false := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : b=true
    · have f := nonempty (b:=b) (g:=i/6) (i:=i%6) a v (.inl e) (by omega)
      rw [show 6*(i/6)+i%6=i by omega] at f
      exact (f h).elim
    exact Bool.eq_false_iff.mpr e
  intro e
  subst b
  refine ⟨6*finalGroup n m,?_⟩
  change (state n m false v (finalGroup n m)).tape=[]
  rw [empty a];rfl

end Tag

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
