import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckRead

/-!
The source operation corresponding to the row intervention
changes only the pending V slots. Every other source transition
is the usual single pop and conditional append. The all-tick
report theorem therefore describes a precise queue rewrite.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck

variable {n m c i j k d t g : Nat} {b : Bool} {v w : Stream}

theorem locate (h : (series c m v i k)[d]?≠(series c m w i k)[d]?) :
    ∃l<k,∃u<6,d=6*l+u ∧ (letter c m v (i+l))[u]?≠(letter c m w (i+l))[u]? := by
  induction k generalizing d i with
  | zero => rw [series,series] at h;contradiction
  | succ k ih =>
    rw [series,series] at h
    by_cases p : d<6
    · rw [List.getElem?_append_left (by rw [letter_width];omega),
        List.getElem?_append_left (by rw [letter_width];omega)] at h
      exact ⟨0,by omega,d,p,by omega,h⟩
    rw [List.getElem?_append_right (by rw [letter_width];omega),
      List.getElem?_append_right (by rw [letter_width];omega),letter_width,letter_width] at h
    obtain ⟨l,s,u,t,e,f⟩ := ih h
    rw [show i+1+l=i+(l+1) by omega] at f
    exact ⟨l+1,by omega,u,t,by omega,f⟩

theorem field_position (a : room n m c)
    (h : (series c m v (2*m+1) (2*c-1))[d]?≠(series c m w (2*m+1) (2*c-1))[d]?) :
    ∃j≤m,d=position m c false j ∧ v j≠w j := by
  obtain ⟨l,s,u,t,e,f⟩ := locate h
  rw [letter,letter] at f
  by_cases p : 2*m+1+l<2*(m+1)
  · rw [if_pos p,if_pos p,if_neg (by omega),if_neg (by omega)] at f
    contradiction
  rw [if_neg p,if_neg p] at f
  by_cases q : 2*c-1≤2*m+1+l ∧ 2*m+1+l≤2*c-1+2*m ∧ (2*m+1+l)%2=1
  · rw [if_pos q,if_pos q] at f
    have g : u=4 := by
      rcases show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | rfl | exact (f rfl).elim
    let j := (2*m+1+l-(2*c-1))/2
    refine ⟨j,by unfold j;omega,?_,?_⟩
    · unfold position j;unfold room at a;simp;omega
    intro r
    unfold j at r
    rw [r] at f;contradiction
  rw [if_neg q,if_neg q] at f;contradiction

theorem exactly (a : room n m c) (b : Bool) (v w : Stream) (d : Nat) :
    (state c m b v (phase m c)).tape[d]?≠(state c m b w (phase m c)).tape[d]? ↔
      ∃j≤m,d=position m c b j ∧ v j≠w j := by
  constructor
  · intro h
    have p : 2*m+1≤limit c m := by unfold limit;unfold room at a;omega
    have f : remaining c m b (2*m+1)=2*c-1 := by unfold remaining;split <;> omega
    rw [phase,intake a v (.inr p),intake a w (.inr p),f] at h
    cases b
    · exact field_position a (d:=d) (v:=v) (w:=w) h
    cases d with
    | zero => exact (h rfl).elim
    | succ d =>
      obtain ⟨j,l,e,q⟩ := field_position a (d:=d) (v:=v) (w:=w) h
      exact ⟨j,l,by rw [e];rfl,q⟩
  rintro ⟨j,l,rfl,p⟩
  rw [live a b v l,live a b w l]
  exact fun q => p (Option.some.inj q)

def switched (c m : Nat) (b : Bool) (v w : Stream) (i : Nat) :=
  if i<6*phase m c then source (input c m b v) i else source (input c m b w) i

theorem normal (c m : Nat) (b : Bool) (v w : Stream) (l : i+1≠6*phase m c) :
    switched c m b v w (i+1)=CTS.next (switched c m b v w i) := by
  rw [switched,switched]
  by_cases h : i<6*phase m c
  · rw [if_pos (by omega),if_pos h,source,plus];rfl
  rw [if_neg (by omega),if_neg h,source,plus];rfl

theorem heads (a : ready n m c b v) (e : ready n m c b w) (l : openGroup c m b g) :
    let f := feed (swap n m c b v w) n m c
    ∃u,report f (11*g)=some u ∧ u.length=6 ∧
      ∀i<6,(switched c m b v w (6*g+i)).tape.head?=u[i]? := by
  dsimp only
  rw [swap_report a e (l.imp_right (by unfold stopTime;omega))]
  split
  · obtain ⟨u,p,h,k⟩ := commands a l
    refine ⟨u,p,h,?_⟩
    intro i d
    rw [switched,if_pos (by omega)]
    exact k _ d
  obtain ⟨u,p,h,k⟩ := commands e l
  refine ⟨u,p,h,?_⟩
  intro i d
  rw [switched,if_neg (by omega)]
  exact k _ d

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
