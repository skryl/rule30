import Rule30.BobbinRelayRailTwentyThreeStrikeIndex
import Rule30.BobbinRelayRailTwentyThreeStrikeAll

/-! Every triangular one-tick permutation of three current operands occurs in the same triggered layout, at common times for every possible input array. The order of the gates is fixed by the circuit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {p : Bool} {q : Bool → Bool} {r : Bool → Bool → Bool} {i t : Nat}

theorem complete (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) :
    ∃t<7993,applies t p q r := by
  have l := (fields p q r).1
  have e : (record 7993 false startBank).testBit (encode p q r)=true := by
    rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true l]
  obtain ⟨v,_,h,z⟩ := recorded 0 7993 _ e
  exact ⟨v,by omega,performs z⟩

theorem rotate (a : Data) (t m : Nat) {j : Nat} (l : j≤i) :
    pins 0 (t+Reset.duration 0 i*m) a j=pins 0 t a j :=
  returns _ _ _ _ _ _ (by unfold pin;omega) (by unfold pin Reset.cut Reset.east;omega)

theorem applies.later (h : applies t p q r) (l : 2≤i) (m : Nat) :
    applies (t+Reset.duration 0 i*m) p q r := by
  intro a
  dsimp only
  rw [show t+Reset.duration 0 i*m+1=t+1+Reset.duration 0 i*m by omega]
  simp only [rotate _ _ _ (show 0≤i by omega),rotate _ _ _ (show 1≤i by omega),
    rotate _ _ _ l]
  exact h a

theorem recurrent (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) :
    ∃t<7993,∀m,applies (t+Reset.duration 0 2*m) p q r := by
  obtain ⟨t,l,h⟩ := complete p q r
  exact ⟨t,l,fun m => h.later (by decide) m⟩

theorem toffoli :
    ∃t<7993,∀m,applies (t+Reset.duration 0 2*m) false (fun _ => false) (fun x y => x && y) :=
  recurrent _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
