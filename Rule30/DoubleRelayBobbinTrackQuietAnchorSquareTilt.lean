import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisResume

/-! Detect mixed derivatives. A Boolean coloring with very few
minority values has a well-defined dominant color even on either
half of the cube. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
set_option Elab.async false


def few (n : Nat) (f : Paint) := min (mass n f) (2^n-mass n f)
def tilt (n : Nat) (f : Paint) := decide (2^n≤2*mass n f)
def clearAt (n : Nat) (f : Paint) := 4*few n f<2^n

theorem equalMass {n : Nat} {u v : Paint} (h : ∀w : Word,w.length=n → u w=v w) :
    mass n u=mass n v := by
  unfold mass
  exact congrArg List.length (List.filter_congr fun w e => h w ((mem _ _).mp e))

private theorem high (n : Nat) (f : Paint) (h : clearAt n f) :
    tilt n f=true ↔ 3*2^n<4*mass n f := by
  unfold clearAt few at h
  rw [tilt,decide_eq_true_eq]
  omega

private theorem low (n : Nat) (f : Paint) (h : clearAt n f) :
    tilt n f=false ↔ 4*mass n f<2^n := by
  unfold clearAt few at h
  rw [tilt,decide_eq_false_iff_not]
  omega

theorem noisy (n : Nat) (f : Paint) :
    mass n (fun w => f w ^^ tilt n f)=few n f := by
  unfold few
  cases t : tilt n f
  · rw [tilt,decide_eq_false_iff_not] at t
    simp only [Bool.xor_false]
    change mass n f=_
    omega
  rw [tilt,decide_eq_true_eq] at t
  simp only [Bool.xor_true]
  have := complement n f
  omega

theorem reverse {n : Nat} {f g : Paint} (h : clearAt n f) (v : ∀w,g w= !f w) :
    tilt n g= !tilt n f := by
  have e := complement n f
  rw [←funext v] at e
  unfold clearAt few at h
  cases u : tilt n f <;> cases y : tilt n g <;> try rfl
  all_goals
    simp only [tilt,decide_eq_true_eq,decide_eq_false_iff_not] at u y
    omega

theorem stay {n : Nat} {f g : Paint} {t : Bool}
    (h : clearAt (n+1) f) (l : clearAt (n+1) g)
    (e : ∀w,f (true::w)=(g (false::w) ^^ t)) :
    tilt (n+1) f=(tilt (n+1) g ^^ t) := by
  have p := cap n (side f false)
  have q := cap n (side g true)
  have r := cap n (side g false)
  have a := high _ _ h
  have b := low _ _ h
  have c := high _ _ l
  have d := low _ _ l
  have x := split n f
  have y := split n g
  rw [Nat.pow_succ] at a b c d
  cases t
  · have z : side f true=side g false := funext (by simpa [side] using e)
    rw [z] at x
    cases t : tilt (n+1) f <;> cases u : tilt (n+1) g <;> try rfl
    all_goals rw [t] at a b;rw [u] at c d;simp only [Bool.false_eq_true,Bool.true_eq_false,
      iff_true,iff_false,true_iff,false_iff] at a b c d;omega
  have z : side f true=fun w => !side g false w := funext (by simpa [side] using e)
  have u := complement n (side g false)
  rw [←z] at u
  cases t : tilt (n+1) f <;> cases v : tilt (n+1) g <;> try rfl
  all_goals rw [t] at a b;rw [v] at c d;simp at a b c d;omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
