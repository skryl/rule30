import Rule30.BobbinRelayRailTwentyThreeResetWave

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
For each target tile, the first number of patch cells that ever
trigger its detector is a computable integer in [1,1281].
It cannot decrease when the target moves farther west.
-/

open Watch (accurate expected probe alarm Arrival code state)
open Transit.Panel (Matches)

def depth (k i : Nat) := 299*(k+5)+372*i+179
def span (k i : Nat) := 23*2^depth k i

variable {k i j r t u : Nat} {a : Data}

theorem cycle (l : r≤1281) (k : Nat) (a : Data) (i : Nat) :
    Matches (frame (patch k a r) (span k i)) (patch k a r) (-↑(372*i+179:Nat)-1) := by
  have e : Matches (patch k a r) (board 0 a) (299*↑(k+5:Nat)-1) :=
    fun q h => outside k a r l _ (by omega)
  have w := Switch.extend (Switch.root e (by omega)) (depth k i)
  rw [show 299*↑(k+5:Nat)-1-(depth k i:Int)= -↑(372*i+179:Nat)-1 by unfold depth;omega] at w
  exact w

theorem again (l : r≤1281) (k : Nat) (a : Data) (i t m : Nat) :
    probe (patch k a r) i (t+span k i*m)=probe (patch k a r) i t := by
  rw [Watch.probe,Nat.add_comm,Ruler.add]
  funext d
  exact (((cycle l k a i).times m).time t) _ (by omega)

def observed (k : Nat) (a : Data) (i r t : Nat) := alarm (probe (patch k a r) i t)
def ever (k : Nat) (a : Data) (i r : Nat) := ∃t,observed k a i r t=true
def date (k : Nat) (a : Data) (i r : Nat) :=
  Odometer.first (observed k a i r) (span k i)
def test (k : Nat) (a : Data) (i r : Nat) := observed k a i r (date k a i r)

theorem test_ok (l : r≤1281) (k : Nat) (a : Data) (i : Nat) :
    test k a i r=true ↔ ever k a i r := by
  constructor
  · exact fun e => ⟨_,e⟩
  rintro ⟨t,h⟩
  let b := span k i
  have p : 0<b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have e : observed k a i r (t%b)=true := by
    rw [←Nat.mod_add_div t b] at h
    exact (congrArg alarm (again l k a i (t%b) (t/b))).symm.trans h
  obtain ⟨_,u,y⟩ := Odometer.first_spec (observed k a i r) b
  cases z : test k a i r with
  | true => rfl
  | false =>
    have eq := u (t%b) (by rw [y z];exact Nat.mod_lt _ p)
    exact eq.symm.trans e

theorem blank (h : ¬ever k a i r) (g : i≤j) (t : Nat) :
    probe (patch k a r) j t=expected a j t := by
  have e : accurate (patch k a r) a i t := by
    intro s _
    by_cases q : probe (patch k a r) i s=expected a i s
    · exact q
    obtain ⟨v,_,_,b,_⟩ := Watch.depart (safe k r a i) q
    exact False.elim (h ⟨v,b⟩)
  exact Watch.extends_to (fun z l => common k a r z (by unfold cut east;omega)) g e t (by omega)

def threshold (k : Nat) (a : Data) (i : Nat) := Odometer.first (test k a i) 1281

private theorem choose (v : Nat → Bool) (n : Nat) (h : v 0=false) (e : v n=true) :
    0<Odometer.first v n ∧ Odometer.first v n≤n ∧ v (Odometer.first v n)=true ∧
      ∀m<Odometer.first v n,v m=false := by
  have w := Switch.least v n e
  obtain ⟨b,z,_⟩ := Odometer.first_spec v n
  refine ⟨Nat.pos_of_ne_zero ?_,b,w,z⟩
  intro q;rw [q,h] at w;contradiction

theorem found (k : Nat) (a : Data) (i : Nat) :
    0<threshold k a i ∧ threshold k a i≤1281 ∧ ever k a i (threshold k a i) ∧
      ∀r<threshold k a i, ¬ever k a i r := by
  obtain ⟨t,_,_,w,_⟩ := first k a i
  have q : test k a i 1281=true := (test_ok (by decide) _ _ _).mpr ⟨t,w.hit⟩
  have h : test k a i 0=false := by
    rw [test,observed,original,Watch.correct,expected,Watch.quiet]
  have e : 0<threshold k a i ∧ threshold k a i≤1281 ∧ test k a i (threshold k a i)=true ∧
      ∀m<threshold k a i,test k a i m=false := choose (test k a i) 1281 h q
  obtain ⟨l,b,f,g⟩ := e
  refine ⟨l,b,(test_ok b _ _ _).mp f,?_⟩
  intro z u v
  exact Bool.false_ne_true ((g z u).symm.trans ((test_ok (r:=z) (by omega) _ _ _).mpr v))

theorem required (h : i≤j) (e : ever k a j r) : ever k a i r := by
  by_cases u : ever k a i r
  · exact u
  obtain ⟨t,b⟩ := e
  rw [observed,blank u h,expected,Watch.quiet] at b
  contradiction

theorem ordered (k : Nat) (a : Data) (h : i≤j) :
    threshold k a i≤threshold k a j :=
  Nat.le_of_not_gt fun g => (found k a i).2.2.2 _ g (required h (found k a j).2.2.1)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
