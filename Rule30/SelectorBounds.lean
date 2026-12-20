import Rule30.SelectorCost
import Rule30.SelectorCycle

/-! Upper and lower bounds in one model. A witness includes a
fixed read site, a fixed choice of input per cell and a board
whose cell values depend only on the corresponding input. -/
namespace Rule30.Selector.Lower

def Achievable (k t : Nat) : Prop :=
  ∃ (i : Int) (site : Int → Input k) (board : Val k → Row),
    Local board site ∧ ∀v,run (board v) t i=answer v

theorem bounds (k : Nat) (hk : 0<k) :
    Achievable k ((396*k+660)*2^k+85) ∧
    ∀t, Achievable k t → 2^k+k≤2*t := by
  constructor
  · rw [←(resources k).1]
    let table := fun (v : Val k) (a : Address k) => v (.data a)
    let address := fun (v : Val k) (j : Fin k) => v (.index j)
    let board := fun v => initial (table v) (address v)
    have existsAt (i : Int) :
        ∃q, ∀v w,v q=w q → board v i=board w i := by
      rcases literal k i with ⟨b,h⟩|⟨a,h⟩|⟨j,h⟩
      · exact ⟨.index ⟨0,hk⟩,fun v w _ => (h _ _).trans (h _ _).symm⟩
      · refine ⟨.data a,fun v w eq => ?_⟩
        unfold board
        rw [h,h]
        exact eq
      · refine ⟨.index j,fun v w eq => ?_⟩
        unfold board
        rw [h,h]
        exact eq
    obtain ⟨site,h⟩ := Classical.axiomOfChoice existsAt
    exact ⟨_,site,board,h,fun v => physical (table v) (address v)⟩
  · rintro t ⟨i,site,board,h,ok⟩
    exact ticks hk h ok

end Rule30.Selector.Lower
