import Rule30.BobbinRelayRailTwentyThreeResetThreshold

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An effective switch at a chosen target. The two rows differ on
one literal site. The gap determining that site has length at most
1281 for all targets and all requested delays.
-/

open Watch (probe accurate expected alarm Arrival)

attribute [local irreducible] threshold

variable {k i j r : Nat} {a : Data}

theorem opens (l : r≤1281) (e : ever k a j r) :
    ∃t,23*k+186*j<t ∧ Arrival (patch k a r) a j t ∧
      ∀m,alarm (probe (patch k a r) j (t+span k j*m))=true := by
  obtain ⟨u,h⟩ := e
  have d : probe (patch k a r) j u≠expected a j u := by
    intro q;rw [observed,q,expected,Watch.quiet] at h;contradiction
  obtain ⟨t,b,_,g,y,z⟩ := Watch.depart (safe k r a j) d
  exact ⟨t,b,⟨g,y,z⟩,fun m => (congrArg alarm (again l k a j t m)).trans g⟩

def pin (k : Nat) (a : Data) (i : Nat) := cut k+↑(threshold k a i-1:Nat)
def selected (k : Nat) (a : Data) (i : Nat) (s : Bool) :=
  patch k a (threshold k a i-1+s.toNat)

theorem on (k : Nat) (a : Data) (i : Nat) :
    selected k a i true=patch k a (threshold k a i) := by
  rw [selected,Bool.toNat_true,Nat.sub_add_cancel (found k a i).1]

theorem off (k : Nat) (a : Data) (i : Nat) :
    ¬ever k a i (threshold k a i-1) := by
  have h := found k a i
  exact h.2.2.2 _ (by omega)

theorem enabled (k : Nat) (a : Data) (i : Nat) (h : j≤i) :
    ∃t,23*k+186*j<t ∧ Arrival (selected k a i true) a j t ∧
      ∀m,alarm (probe (selected k a i true) j (t+span k j*m))=true := by
  rw [on]
  exact opens (found k a i).2.1 (required h (found k a i).2.2.1)

theorem disabled (k : Nat) (a : Data) (i : Nat) (h : i≤j) (t : Nat) :
    probe (selected k a i false) j t=expected a j t :=
  blank (off k a i) h t

theorem fixed (k : Nat) (a : Data) (i : Nat) (z : Int) (l : z≠pin k a i) :
    selected k a i true z=selected k a i false z :=
  adjacent k a (threshold k a i-1) z l

private theorem distinct {x y : Row} {p : Int} {t : Nat}
    (u : ∀z,z≠p → x z=y z) (h : Arrival x a i t) (l : probe y i t=expected a i t) :
    x p≠y p := by
  intro e
  have q : x=y := by
    funext z
    by_cases r : z=p
    · rw [r,e]
    exact u z r
  have g := h.hit
  rw [q,l,expected,Watch.quiet] at g
  contradiction

theorem separates (k : Nat) (a : Data) (i : Nat) :
    selected k a i true (pin k a i)≠selected k a i false (pin k a i) := by
  obtain ⟨t,_,h,_⟩ := enabled k a i (Nat.le_refl _)
  exact distinct (fixed k a i) h (disabled k a i (Nat.le_refl i) t)

theorem bounds (k : Nat) (a : Data) (i : Nat) :
    cut k≤pin k a i ∧ pin k a i<east k := by
  have h := found k a i
  unfold pin cut
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
