import Rule30.HiddenTileWillowQueue

/-! Recover exact finite inputs of a packet program by certifying a
single packed forward orbit. Shielding and one-sided invertibility
make that certificate valid for every continuation on either side. -/
namespace Rule30.HiddenTile.Willow
open Routing.Op (LeftEq Pins recover readied)
open Two.Feedback.Control.Dense (cmd load safe shielded)
open Watched.Control.Motion.Vault.Ray (walk)
open Mast (row)
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Fir (view)

def sample (n z : Nat) := view (row z) n
def accepts : Nat → List Nat → Bool
  | _,[] => true
  | z,q::qs => ((z >>> (19*qs.length))%2^19 == q) && accepts (walk z 13) qs

variable {qs : List Nat} {z : Nat} {x y : Row}

private theorem chart (z : Nat) : Top (row z) 0 z := by
  intro i
  rw [row,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

private theorem next (m z : Nat) :
    Pins ((cmd 0).turn (sample (19+m) z)) m (sample m (walk z 13)) := by
  intro i l _
  have p := (chart z).run 13 (↑m+i).toNat
  rw [Ruler.frame,show (0:Int)+↑(↑m+i).toNat+↑(13:Nat)=↑m+i+13 by omega] at p
  change run (sample (19+m) z) 13 (i+13-19)=_
  simp only [sample,Fir.view_run,view]
  rw [show (↑(19+m:Nat):Int)+(i+13-19)=↑m+i+13 by omega,p,
    Mast.row,if_neg (by omega)]

theorem certificate (g : qs.all safe=true) (a : accepts z qs=true)
    (h : LeftEq x (load qs y)) : Strip x (-↑(19*qs.length:Nat)) (19*qs.length) z := by
  have p : Pins x (19*qs.length) (sample (19*qs.length) z) := by
    induction qs generalizing z x with
    | nil => intro i _ u;simp only [List.length_nil,Nat.mul_zero] at *;omega
    | cons q qs ih =>
      rw [List.all_cons,Bool.and_eq_true] at g
      rw [accepts,Bool.and_eq_true,beq_iff_eq] at a
      rw [load] at h
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      have b := shielded g.1
      have c := readied b h
      have f : (cmd q).Present (sample (19+19*qs.length) z) := by
        intro i l
        change i<19 at l
        change q.testBit i=sample _ _ (-(19:Int)+↑i)
        rw [←a.1,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
          sample,view,Mast.row,if_neg (by omega),
          show (↑(19+19*qs.length:Nat)+(-(19:Int)+↑i)).toNat=19*qs.length+i by omega]
      exact recover b c.1 f (n:=19*qs.length)
        (fun i l u => (ih g.2 a.2 c.2 i l u).trans ((next _ _ i l u).symm))
  intro i l
  rw [p _ (by omega) (by omega),sample,view,Int.add_neg_cancel_left,Mast.row,
    if_neg (by omega),show (↑i:Int).toNat=i by omega]

end Rule30.HiddenTile.Willow
