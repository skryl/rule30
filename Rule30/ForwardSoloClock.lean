import Rule30.ForwardScout

/-!
The first real command starts at the original Queue opening. The
first append moves to the late openings. A scan to the end from
either family reaches an odd multiple of eight rear units. The
very next strict probe costs eight units in both cases.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open ForwardBounce (Desk Search Follows Survey AtLevel level scale point)

def discount (late bit : Bool) : Nat := (if late then 116 else 132)+(if bit then 2 else 0)

theorem shift (late bit : Bool) (n : Nat) (w : Word) :
    point true n (w++[bit])=point late n w+discount late bit*scale n w := by
  cases late <;> cases bit <;>
    simp [point,ForwardBounce.date_stage,ForwardBounce.scale_put,
      ForwardBounce.stage_put,ForwardBounce.Digit,discount] <;> omega

theorem bounded (late bit : Bool) (x : Int) :
    let v : Int := 8-discount late bit;
    -1≤(x+v)/128-x/128 ∧ (x+v)/128-x/128≤1 ∧
    0≤(x+v)%128 ∧ (x+v)%128<128 := by
  apply ForwardLocal.speed
  · cases late <;> cases bit <;> decide
  cases late <;> cases bit <;> decide

theorem terminal (late : Bool) (n : Nat) (w : Word) :
    AtLevel ((if late then 24 else 8)*scale n w) (3+level n w) := by
  cases late
  · refine ⟨0,?_⟩
    rw [Nat.pow_add]
    change 8*scale n w=8*scale n w*1
    omega
  refine ⟨1,?_⟩
  rw [Nat.pow_add]
  change 24*scale n w=8*scale n w*3
  omega

variable {O d n : Nat} {H : Search} {R : Desk → Prop} {a : Desk}
  {w : Word} {late : Bool}

theorem scan (f : Follows O d H R) (g : R a) (h : O+a.time=point late n w) :
    ∃ b, Survey H a b ∧ R b ∧ O+b.time=(if late then 24 else 8)*scale n w := by
  induction w generalizing n a with
  | nil =>
    obtain ⟨b,r,p,q⟩ := f.endmark g h
    exact ⟨_,.last r,p,q⟩
  | cons bit w ih =>
    obtain ⟨b,r,p,q⟩ := f.pop g h
    obtain ⟨c,s,i,m⟩ := ih p q
    rw [scale,ForwardBounce.level_pop]
    exact ⟨_,.step r s,i,m⟩

end Rule30.ForwardSolo
