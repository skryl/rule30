import Rule30.BobbinRelayRailTwentyThreeGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
open Switch
open Transit.Panel (Matches)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
For a fixed finite gap it suffices to test one finite period of
ordinary Rule 30 gates. The search never depends on the supplied
operand or selector.
-/

theorem repeat_value (k r j n : Nat) (b : Bool) :
    value k r b (46*(j+span k r 6*n))=value k r b (46*j) := by
  have h : Local 6 (fun x => x (-6)) := fun e => e _ (by decide) (by decide)
  rw [reference,reference,show 46*(j+span k r 6*n)=46*j+span k r 6*(46*n) by
    rw [Nat.mul_add,Nat.mul_left_comm 46 (span k r 6) n]]
  exact congrArg (fun y => y ^^ b) (timed h k r (constant b) (46*j) (46*n))

theorem repeat_state (k r j n : Nat) :
    sensitive k r (j+span k r 6*n)=sensitive k r j := by
  rw [sensitive,sensitive,repeat_value,repeat_value]

def date (k r : Nat) := Odometer.first (sensitive k r) (span k r 6)
def live (k r : Nat) := sensitive k r (date k r)

theorem detect (k r : Nat) :
    live k r=true ↔ ∃ j, sensitive k r j=true := by
  constructor
  · exact fun e => ⟨_,e⟩
  rintro ⟨t,h⟩
  let b := span k r 6
  have l : 0<b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have e : sensitive k r (t%b)=true := by
    rw [←Nat.mod_add_div t b] at h
    exact (repeat_state k r (t%b) (t/b)).symm.trans h
  obtain ⟨_,u,y⟩ := Odometer.first_spec (sensitive k r) b
  cases z : live k r with
  | true => rfl
  | false =>
    have eq := u (t%b) (by rw [y z];exact Nat.mod_lt _ l)
    exact eq.symm.trans e

def edge (k : Nat) := Odometer.first (live k) (far k)-1

private theorem boundary (f : Nat → Bool) (n : Nat) (z : f 0=false) (e : f n=true) :
    f (Odometer.first f n-1+1)=true ∧ f (Odometer.first f n-1)=false := by
  have w := least f n e
  have l : 0<Odometer.first f n := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq,z] at w
    contradiction
  obtain ⟨_,q,_⟩ := Odometer.first_spec f n
  rw [Nat.sub_add_cancel l]
  exact ⟨w,q _ (by omega)⟩

theorem found (k : Nat) : live k (edge k+1)=true ∧ live k (edge k)=false := by
  refine boundary (live k) (far k) ?_ ?_
  · rw [live,sensitive,intact,intact]
    rfl
  apply (detect _ _).mpr
  refine ⟨jump (23*k+5),?_⟩
  rw [sensitive,copied,copied]
  rfl

theorem closed (k j : Nat) :
    value k (edge k) false (46*j)=value k (edge k) true (46*j) := by
  by_cases e : value k (edge k) false (46*j)=value k (edge k) true (46*j)
  · exact e
  have g : sensitive k (edge k) j=true := (by decide : ∀ x y : Bool,x≠y → (x ^^ y)=true) _ _ e
  have u := (detect _ _).mpr ⟨_,g⟩
  rw [(found k).2] at u
  contradiction

def event (k : Nat) := date k (edge k+1)

private theorem delay (k r j : Nat) (d : sensitive k r j=true) : k<2*j := by
  apply Nat.lt_of_not_le
  intro h
  rw [sensitive,quiet _ _ _ _ h,quiet _ _ _ _ h] at d
  exact Bool.false_ne_true d

theorem delayed (k : Nat) : k<2*event k :=
  delay k (edge k+1) (event k) (found k).1

private theorem prior (k r j : Nat) (l : j<date k r) :
    value k r false (46*j)=value k r true (46*j) := by
  have q := (Odometer.first_spec (sensitive k r) (span k r 6)).2.1 j l
  rw [sensitive] at q
  exact (by decide : ∀ x y : Bool,(x ^^ y)=false → x=y) _ _ q

theorem earlier (k j : Nat) (l : j<event k) :
    value k (edge k+1) false (46*j)=value k (edge k+1) true (46*j) :=
  prior _ _ _ l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
