import Rule30.BobbinRelayRailFifteenBranchPickFlip

/-! Split long certificates into independent kernel checks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

theorem connect {a b c : Trace} {s t : Plan} {w : Nat}
    (e : verifyFor lastFive b s w a=true)
    (f : verifyFor lastFive c t (w >>> width s) b=true) :
    verifyFor lastFive c (s++t) w a=true := by
  induction s generalizing w a with
  | nil =>
    rw [verifyFor,beq_iff_eq] at e
    subst b
    exact f
  | cons p s ih =>
    obtain ⟨l,z⟩ := p
    rw [verifyFor,Bool.and_eq_true] at e
    rw [List.cons_append,verifyFor,Bool.and_eq_true]
    rw [width,Nat.shiftRight_add] at f
    exact ⟨e.1,ih e.2 f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
