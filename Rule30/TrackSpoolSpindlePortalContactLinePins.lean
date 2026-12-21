import Rule30.TrackSpoolSpindlePortalContactLineRoom

/-!
The entire line is fixed apart from literal input sites. The
two possible selector traces differ on the fast rail exactly while
the loaded prefix is empty.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact.Line
variable {w v : Tape} {a b : Bool}

def wire (j : Nat) := slot (padding+j)

theorem selector (a : Bool) (w : Tape) : host a w 1456=a := by
  have t := budget.2
  rw [host,board,←t,literal,flag,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]

theorem data (a : Bool) (w : Tape) (d : Nat) :
    host a w (wire d)=(raw first false (wire d) ^^ w d) := by
  have t := east first
  rw [host,board,common first a false _ (by rw [wire,number];omega),
    flag,wire,number,decide_eq_true (by omega),Bool.true_and,
    show (-((-4:Int)-2*↑(padding+d:Nat))-4).toNat/2=padding+d by omega,padded,
    if_neg (by omega),Nat.add_sub_cancel_left]

theorem outside (a b : Bool) (w v : Tape) (z : Int)
    (g : z≠1456) (h : ∀d,z≠wire d) :
    host a w z=host b v z := by
  rw [host,host,board,board,common first a b _ (by rw [budget.2];exact g),flag,flag]
  by_cases t : z≤ -4 ∧ z%2=0
  · have u : (-z-4).toNat/2<padding := by
      by_cases l : (-z-4).toNat/2<padding
      · exact l
      exact False.elim (h ((-z-4).toNat/2-padding) (by rw [wire,number];omega))
    rw [padded,padded,if_pos u,if_pos u]
  rw [decide_eq_false t,Bool.false_and,Bool.false_and]

theorem eastBlank (a : Bool) (w : Tape) (z : Int) (g : 1456<z) : host a w z=false := by
  have u := clean first 0 a (padded w) (z:=z) (Or.inr (by rw [budget.2];omega))
  rw [array,if_neg (by rw [limit];omega)] at u
  exact u

theorem routeAt (w : Tape) (d : Nat) :
    trail false w (padding+d)≠trail true w (padding+d) ↔ Zero w d := by
  refine (route (padded w) (padding+d)).trans ?_
  refine ⟨?_,stretch⟩
  intro p i l
  have g := p (padding+i) (by omega)
  rwa [padded,if_neg (by omega),Nat.add_sub_cancel_left] at g

end Contact.Line

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
