import Rule30.DoubleRelayBobbinTrackPulseLoopEncoding

/-! Each appointment starts with the same raw word. The physical
second marker delays its completion by eight ticks if admitted. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan
set_option Elab.async false

variable {b : Bool} {X : Nat → Row} {x : Row}

def date (b : Bool) (X : Nat → Row) (n : Nat) :=
  (plan b).arrive X (span b*n)

theorem appointments (f : (plan b).Follows X) (g : (plan b).Installed (X 0)) (t : Nat) :
    first X t ↔ t%span b=0 := by
  rw [f.opening g]
  exact decide_eq_true_iff

theorem times (f : (plan b).Follows X) (g : (plan b).Installed (X 0)) (t : Nat) :
    last X t ↔ ∃n,t=date b X n := by
  rw [f.closing g]
  constructor
  · rintro ⟨s,u,rfl⟩
    have e : s%span b=0 := of_decide_eq_true u
    have v := Nat.div_add_mod s (span b)
    rw [e,Nat.add_zero] at v
    exact ⟨s/span b,by rw [date,v]⟩
  rintro ⟨n,rfl⟩
  exact ⟨_,ask b n,rfl⟩

theorem separated (b : Bool) (X : Nat → Row) (n : Nat) :
    date b X n + (span b-8) ≤ date b X (n+1) ∧
    date b X (n+1) ≤ date b X n + span b+8 := by
  have u := (plan b).bounds X (span b*n)
  have v := (plan b).bounds X (span b*(n+1))
  have l : 8≤span b := by cases b <;> decide
  unfold date
  rw [Nat.mul_succ] at v ⊢
  omega

theorem clock (g : (plan b).Installed x) (n : Nat) :
    let t := span b*n
    first (run x) t ∧ run x (t+3) 2=data (run x t) ∧
    date b (run x) n=(if block (run x t) then t else t+8) ∧
    last (run x) (date b (run x) n) := by
  intro t
  have f := ordinary (plan b) x
  refine ⟨(f.opening g t).mpr (ask b n),(gate g (ask _ n)).2.2,?_,
    (times f g _).mpr ⟨_,rfl⟩⟩
  rw [date,done g (ask b n)]
  unfold t
  cases block (run x (span b*n)) <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
