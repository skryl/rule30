import Rule30.DoubleRelayFreshReach

/-!
Recover every source head from the two raw sites and the return
station. The payload highs also have their own unclocked channel.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (returnTime)

def sourceRead (s : Supply) (x : Row) (k p : Nat) : Bool :=
  if p<4 then raw x (index s k (p+p/2)) else
  if p<s.later.length+4 then older s k (p-4) x else
  if p=s.later.length+4 then decide (Pent.read (run x (returnTime (held s k s.later.length)))≠0)
  else if p<s.later.length+7 then raw x (reuse s k (p-(s.later.length+5))) else
  if p=s.later.length+7 then decide (Pent.read (run x (returnTime (reuse s k 2)))≠0)
  else decide (Pent.read (run x (returnTime (marker s k (p-(s.later.length+8)))))=0)

theorem heads (s : Supply) (z : Bits) (k p : Nat) (l : p<phases s.later) :
    (here s z k p).tape.head?=some (sourceRead s (input s z) k p) := by
  change (queue _ _ _ _).head?=_
  by_cases h : p<4
  · rw [young _ _ _ _ (by omega),(front _ _ _ h).2,sourceRead,if_pos h]
    obtain ⟨a,b,_,c,d,_⟩ := writes s z k
    have v : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
    rcases v with rfl|rfl|rfl|rfl
    · exact congrArg some (firstPin a).symm
    · rw [show 1+1/2=(1:Nat) by rfl, firstPin b];simp [invert]
    · exact congrArg some (firstPin c).symm
    rw [show 3+3/2=(4:Nat) by rfl, firstPin d];simp [invert,swap]
  rw [sourceRead,if_neg h]
  by_cases a : p<s.later.length+4
  · let j := p-4
    have b : j<s.later.length := by unfold j;omega
    have f : j<(old s k).length := by rwa [old_length]
    rw [if_pos a,(crossed _ _ _ j b).2.2.2.2,show p=j+4 by unfold j;omega,delayed _ _ _ _ (by omega),
      bit,List.getElem?_eq_getElem f,List.drop_eq_getElem_cons f]
    rfl
  rw [if_neg a]
  by_cases b : p=s.later.length+4
  · rw [if_pos b,b,delayed _ _ _ _ (by omega),List.drop_eq_nil_of_le (by rw [old_length];omega),
      received,retained _ _ _ _ (by omega),decide_eq_true (nonzero _)]
    rfl
  rw [if_neg b]
  by_cases c : p<s.later.length+7
  · rw [if_pos c]
    obtain ⟨u,v,_⟩ := controls s z k
    have g : p=s.later.length+5 ∨ p=s.later.length+6 := by omega
    rcases g with rfl | rfl
    · rw [show s.later.length+5-(s.later.length+5)=0 by omega,firstPin u]
      exact congrArg List.head? (entrance (old s k) s.later (spin z k) 0 (by decide)).1
    rw [show s.later.length+6-(s.later.length+5)=1 by omega,firstPin v]
    exact congrArg List.head? (entrance (old s k) s.later (spin z k) 1 (by decide)).1
  rw [if_neg c]
  by_cases d : p=s.later.length+7
  · have v : result s z (reuse s k 2)=pack (spin z k) := atReuse _ _ _ _ (by decide)
    rw [if_pos d,d,received,v,decide_eq_true (nonzero _)]
    exact congrArg List.head? (entrance (old s k) s.later (spin z k) 2 (by decide)).1
  let i := p-(s.later.length+8)
  have u : i<6 := by unfold phases at l;unfold i;omega
  rw [if_neg d,received,atMarker _ _ _ i u,show p=s.later.length+8+i by unfold i;omega,
    (transfer _ _ _ _).1,(arm _ _ _ u).2]
  simp [pulse]

theorem faithful (s : Supply) (z : Bits) (k p : Nat) (l : p<phases s.later) :
    (source s z (phases s.later*k+p)).tape.head?=some (sourceRead s (input s z) k p) := by
  rw [reached _ _ _ _ (by omega),heads _ _ _ _ l]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
