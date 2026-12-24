import Rule30.BobbinRelayRailTwentyThreeStrikeDialGate

/-! A finite search installs the timer. Only the delay enters the search. The three gate operands are supplied afterwards. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial

def carrier (n : Nat) : Row := active (4*n) (fun _ => false)

def seek (n : Nat) : Nat → Nat → Nat
  | 0, j => j
  | f+1, j =>
    if toggle (carrier n) 0 j = toggle (idle (fun _ => false)) 0 j then seek n f (j+1)
    else j

def selected (n : Nat) := seek n (Reset.limit (4*n) 0+1) 0
def timer (n : Nat) := crop (carrier n) (selected n+1-width n)

theorem reaches {n t j f : Nat} (q : Turn (4*n) (fun _ => false) 0 t)
    (l : j≤t) (r : t≤j+f) : seek n f j=t := by
  induction f generalizing j with
  | zero => rw [seek];omega
  | succ f ih =>
    by_cases h : j=t
    · subst j
      rw [seek,if_neg (show toggle (carrier n) 0 t≠_ from q.changed)]
    rw [seek,if_pos (show toggle (carrier n) 0 j=_ from q.prior j (by omega))]
    exact ih (by omega) (by omega)

theorem ready (n : Nat) (p : 0<n) : Timed n (timer n) := by
  obtain ⟨t,l,q,h⟩ := supply n p
  unfold timer selected
  rw [reaches q (Nat.zero_le _) (by omega)]
  exact h

def seed (n : Nat) := install n (timer n)

theorem scope (n : Nat) (s a b : Bool) (z : Int) (h : z< -7 ∨ 184*↑n-5<z) :
    seed n s a b z=false := by
  apply finite
  unfold pin width
  omega

theorem single (n : Nat) (s a b u v w : Bool) (z : Int) (h : z< -7 ∨ -5<z) :
    seed n s a b z=seed n u v w z := by
  apply other
  unfold pin
  omega

theorem pins (n : Nat) (s a b : Bool) :
    seed n s a b (-5)=s ∧ seed n s a b (-6)=(a ^^ dataSign n (timer n)) ∧
    seed n s a b (-7)=(b ^^ targetSign n (timer n)) :=
  literal n (timer n) s a b

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
