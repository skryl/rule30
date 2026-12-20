import Rule30.BobbinRelayRailTwentyThreeSwitch

/-! The compiler can search finite gaps for the first one that
ever trips a given local test. No halting oracle is used. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler (frame)
open Transit.Panel (Matches)
variable {x y : Row} {p j : Int} {a : Data} {k r d t : Nat}

abbrev Test := Row → Bool
def Local (d : Nat) (f : Test) :=
  ∀ {x y : Row}, (∀j,-↑d≤j → j≤0 → x j=y j) → f x=f y
def atTime (f : Test) (x : Row) (t : Nat) := f (frame x t)
def runs (f : Test) (x : Row) := ∃t,atTime f x t=true

variable {f : Test}

theorem timed (h : Local d f) (k r : Nat) (a : Data) (t n : Nat) :
    atTime f (gap k a r) (t+span k r d*n)=atTime f (gap k a r) t := by
  unfold atTime
  rw [Nat.add_comm,Ruler.add]
  exact h (fun j l _ => (((returns k a r d).times n).time t) j (by omega))

theorem least (v : Nat → Bool) (n : Nat) (g : v n=true) :
    v (Odometer.first v n)=true := by
  obtain ⟨_,_,e⟩ := Odometer.first_spec v n
  cases h : v (Odometer.first v n) with
  | true => rfl
  | false => rw [e h] at h;exact h.symm.trans g

def check (d : Nat) (f : Test) (k : Nat) (a : Data) (r : Nat) : Bool :=
  let v := atTime f (gap k a r)
  v (Odometer.first v (span k r d))

theorem detects (h : Local d f) (k : Nat) (a : Data) (r : Nat) :
    check d f k a r=true ↔ runs f (gap k a r) := by
  let b := span k r d
  let v := atTime f (gap k a r)
  change v (Odometer.first v b)=true ↔ _
  constructor
  · exact fun e => ⟨_,e⟩
  rintro ⟨t,g⟩
  have l : 0<b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have e : v (t%b)=true := by
    rw [←Nat.mod_add_div t b] at g
    exact (timed h k r a (t%b) (t/b)).symm.trans g
  obtain ⟨_,u,y⟩ := Odometer.first_spec v b
  cases z : v (Odometer.first v b) with
  | true => rfl
  | false =>
    have eq := u (t%b) (by rw [y z];exact Nat.mod_lt _ l)
    exact (eq.symm.trans e)

def cutoff (d : Nat) (f : Test) (k : Nat) (a : Data) (N : Nat) :=
  Odometer.first (check d f k a) N

theorem threshold (h : Local d f) (e : ¬runs f (board 0 a))
    (w : runs f (gap k a r)) :
    let m := cutoff d f k a r
    0<m ∧ m≤r ∧ runs f (gap k a m) ∧ ∀n<m,¬runs f (gap k a n) := by
  let m := cutoff d f k a r
  have g := (detects h k a m).mp (least _ _ ((detects h k a r).mpr w))
  obtain ⟨l,b,_⟩ := Odometer.first_spec (check d f k a) r
  refine ⟨Nat.pos_of_ne_zero ?_,l,g,?_⟩
  · intro z
    change m=0 at z
    rw [z,empty] at g;exact e g
  intro n u v
  have bad := (b n u).symm.trans ((detects h k a n).mpr v)
  exact Bool.false_ne_true bad

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
