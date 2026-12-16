import Rule30.TagRelayApexSustainFlight
import Rule30.TagRelayApexFeedbackReceive

/-! The merged loop delivers exactly those nominal phase-five
packets that were not completely erased. -/
namespace Rule30.TagRelay.Apex.Sustain
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Fixed (tone)

abbrev profile := Feedback.profile

namespace Loop

variable (L : Loop) {x : Row} {i : Nibble} {t : Nat}

theorem column (g : L.Prepared x i) (e : Faults) (n : Nat)
    (l : t≤2161+9*distance L.k) :
    L.trial x e (L.visit*n+t) sensor=profile (L.position i n) (e n) t := by
  simpa only [L.independent] using L.core.column g e n l

theorem silent (g : L.Prepared x i) (e : Faults) (n j : Nat)
    (a : 22≤j) (b : j≤422) : L.trial x e (L.visit*n+j) sensor=false :=
  L.core.silent g e n j a b

theorem within (g : L.Prepared x i) (e : Faults) (dense hit : Bool)
    (n t : Nat) (l : t<L.visit) :
    Loss.Detect.test 9 dense hit (L.trial x e) (L.visit*n+t) ↔
      arriving (L.position i n) (e n)=5 ∧ decide (e n=.nick)=hit ∧
        t=(if hit then 2104 else 2109) := by
  simpa only [L.independent] using L.core.within g e dense hit n t l

theorem classified (g : L.Prepared x i) (e : Faults) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test 9 dense hit (L.trial x e) t ↔
      ∃n,t=L.visit*n+(if hit then 2104 else 2109) ∧
        arriving (L.position i n) (e n)=5 ∧ decide (e n=.nick)=hit := by
  simpa only [L.independent] using L.core.classified g e dense hit t

theorem detected (g : L.Prepared x i) (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 9 dense (L.trial x e) t ↔
      ∃n,t=L.visit*n+2104 ∧ L.position i n=5 ∧ e n≠.blank := by
  simpa only [L.independent] using L.core.detected g e dense t

end Loop
end Rule30.TagRelay.Apex.Sustain
