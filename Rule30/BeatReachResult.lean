import Rule30.BeatReachSignal

namespace Rule30.Coupler.Beat.Reach
open Center.Reverse (word short)
open Center.Masks (repeatBlock repeat_bit full full_bit pre pre_step)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 262144
set_option Elab.async false

variable {z : Row} {a : Int} {j t k n : Nat}

/-! No timer is required. Permanent silence is equivalent to
the exact clock in an expanding region, on every tick. -/

def Clear (z : Row) (a : Int) :=
  ∀k t : Nat,15*k≤t → ∀i≤a+10*↑k+1,run z t i=clock a t i

theorem quiet (h : Ready z a) : (∀t,¬Pair z (a-1) t) ↔ Clear z a := by
  constructor
  · intro v k t l i d
    apply Classical.byContradiction
    intro e
    obtain ⟨s,_,p⟩ := respond h l i d e
    exact v s p.1
  intro c t p
  obtain ⟨l,u,v⟩ := p
  rw [c 0 _ (by omega) _ (by omega),←orbit] at u v
  exact silent a t ⟨l,u,v⟩

theorem alarm (h : Ready z a) :
    (∃t,Pair z (a-1) t) ↔
      ∃k t : Nat,15*k≤t ∧ ∃i≤a+10*↑k+1,run z t i≠clock a t i := by
  constructor
  · rintro ⟨t,p⟩
    apply Classical.byContradiction
    intro e
    apply (quiet h).mpr _ t p
    intro k j l i d
    exact Classical.byContradiction fun f=>e ⟨k,j,l,i,d,f⟩
  rintro ⟨k,t,l,i,d,e⟩
  obtain ⟨s,_,v⟩ := respond h l i d e
  exact ⟨s,v.1⟩

end Rule30.Coupler.Beat.Reach
