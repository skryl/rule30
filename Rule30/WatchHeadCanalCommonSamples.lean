import Rule30.WatchHeadCanalCommonVerdict

/-! Complete local test words through the decision. The receiver
visits alternating rejections well before the two histories diverge. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
open Packet Plan.Packed

def commonBytes : List Nat :=
  [123,123,251,123,251,123,251,123,123,123,251,123,251,123,251,123,251,123,251,
   123,251,123,251,123,251,123,251,123,251,123,251,123,251,123]

def samples (a : Bool) :=
  commonBytes ++ (if a then [123,123,123,219,67] else [251,123,251,123,251])

private def review : List Nat → Nat → Nat → Bool
  | [],_,_ => true
  | u::us,t,z => (z%256==u) && (us.isEmpty || inspect (review us) 13 t z)

private theorem checked {t z : Nat} {us : List Nat} (h : review us t z=true)
    (b : Int) (i : Nat) (hi : i<us.length) :
    Has (run (lay b t z) (13*i)) (b+1) 8 us[i] := by
  induction us generalizing i t z with
  | nil => simp at hi
  | cons u us ih =>
    rw [review,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
    cases i with
    | zero =>
      intro j hj
      have e : z%2^8=u := h.1
      rw [List.getElem_cons_zero,Nat.mul_zero,run,upper,←e,Nat.testBit_mod_two_pow,
        decide_eq_true hj,Bool.true_and]
    | succ i =>
      have g : i<us.length := by simpa using hi
      have a := h.2.resolve_left (by cases us <;> simp_all)
      obtain ⟨_,y,q,r⟩ := inspected a b
      rw [List.getElem_cons_succ,show 13*(i+1)=13+13*i by omega,run_add,r]
      exact ih q i g

set_option Elab.async false
set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
private theorem verified : ∀ a : Bool,
    inspect (review (samples a)) 4 0 (fuel (tape a))=true := by decide +kernel

theorem reading (n : Nat) (a : Bool) (i : Nat) (hi : i<(samples a).length) :
    Has (run (board n a) (4+13*i)) (site n+1) 8 (samples a)[i] := by
  obtain ⟨_,z,q,e⟩ := inspected (verified a) (site n)
  rw [board,run_add,e]
  exact checked q _ _ _

theorem decisions : ∀ a : Bool, (samples a).length=39 ∧
    ∀ i : Fin (samples a).length, Probe.test (samples a)[i.val] = (a && (i.val==38)) :=
  by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
