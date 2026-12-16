import Rule30.BobbinWeftDeadline

/-! Sharpness uses only the independent guard delay. Keep the program,
controller, width, index, polarity and boot time fixed. The result is
about the first stationary signal of the board. A delayed board need
not still satisfy a particular source simulation certificate. -/
namespace Rule30.ForwardLoom.Bobbin.Weft.Deadline
open Copper.GuardDuet (Board)
open BoardBound (Last)
set_option Elab.async false
set_option maxRecDepth 12000

variable (b : Board)

def slack (t : Nat) := 533*(2*b.resolve+766+b.socket.width+2*b.flight)+680*t
def delay (k : Nat) := {b with k:=k}

theorem upper (r t : Nat) (h : (↑r:Int)<b.lodge.roof-b.shift+↑t) :
    533*r≤147*(b.due-t)+slack b t := by
  change (↑r:Int)<b.crown+↑b.socket.width-b.shift+↑t at h
  unfold Board.due Copper.GuardCompact.due Copper.GuardCompact.links
    Copper.GuardCompact.bound slack
  unfold Board.crown Board.shift Board.links Board.station Board.cut
    Copper.GuardCompact.links Copper.GuardCompact.bound at h
  omega

theorem unbounded (k : Nat) : k<(delay b k).due := by
  let d := delay b k
  have e : 0<d.unit := by have := d.enough;omega
  have m : k<d.release := by
    have a : k<1+2*d.flip.toNat+4*(d.size+1+d.k) := by change k<1+2*d.flip.toNat+4*(d.size+1+k);omega
    exact Nat.lt_of_lt_of_le a (Nat.le_mul_of_pos_left _ e)
  have u : d.trigger≤d.due := Nat.le_add_right _ _
  unfold Board.trigger Board.land at u
  change k<d.due
  omega

theorem sharp (h : b.good=true) (t p q c : Nat) (l : 147*p<533*q) :
    ∃ k r,let d := delay b k
          t<d.due ∧ Last (run d.row t) r ∧
            Watched.Control.First (run d.row t) (d.due-t) ∧
            p*r+c<q*(d.due-t) := by
  let k := 4*(q*slack b t+147*c)+t
  let d := delay b k
  have n : 4*(q*slack b t+147*c)+t<d.due := unbounded b k
  obtain ⟨r,a,g,u⟩ := span d t
  have y := upper d r t u
  rw [show slack d t=slack b t from rfl] at y
  have f : t<d.due := by omega
  have good := d.report (show d.good=true from h)
  refine ⟨k,r,f,a,⟨?_,?_⟩,?_⟩
  · change Watched.alarm.fires (run (run d.row t) (d.due-t))
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt f)]
    exact good.1
  · intro i z
    change i<d.due-t at z
    change ¬Watched.alarm.fires (run (run d.row t) i)
    rw [←run_add]
    exact good.2 _ (by omega)
  have j := Nat.mul_le_mul_left q y
  have v := Nat.mul_le_mul_right r (show 147*p+1≤533*q by omega)
  rw [Nat.mul_left_comm q 533,Nat.mul_add,Nat.mul_left_comm q 147] at j
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at v
  change p*r+c<q*(d.due-t)
  omega

end Rule30.ForwardLoom.Bobbin.Weft.Deadline
