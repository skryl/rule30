import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightNear

/-!
Every eight ticks a gate on six consecutive cells writes the next first input, one site west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def seed (w : Nat) : Row :=
  fun i => if i<0 then west (-1-i).toNat else w.testBit i.toNat

def site (x : Row) (o : Int) (k : Nat) := Rule30.run x (8*k) (o-↑k)

def inputs (x : Row) (o : Int) (k : Nat) := word (Rule30.run x (8*k)) (o-↑k) 6

variable {x : Row} {o : Int}

theorem restore (h : Wall x o) : Wall (Rule30.run x 8) (o-1) := by
  intro j
  by_cases e : j<7
  · exact (near h).2 _ e
  obtain ⟨k,d⟩ : ∃k,j=k+7 := ⟨j-7,by omega⟩
  rw [d]
  exact far h _

theorem repeats (h : Wall x o) (k : Nat) :
    Wall (Rule30.run x (8*k)) (o-↑k) := by
  induction k with
  | zero => simpa [Rule30.run] using h
  | succ k ih =>
    rw [Nat.mul_succ,Rule30.run_add,show o-↑(k+1 : Nat)=o-↑k-1 by omega]
    exact restore ih

theorem feedback (h : Wall x o) (k : Nat) :
    site x o (k+1)=gate (inputs x o k) ∧ (inputs x o k).testBit 0=site x o k := by
  constructor
  · rw [site,Nat.mul_succ,Rule30.run_add,show o-↑(k+1 : Nat)=o-↑k-1 by omega]
    exact (near (repeats h k)).1
  rw [inputs,takeWord _ _ _ _ (by decide),show o-↑k+↑(0:Nat)=o-↑k by omega]
  rfl

theorem wall (w : Nat) : Wall (seed w) 0 := by
  intro j
  rw [seed,if_pos (by omega),show ((-1:Int)-(0-1-↑j)).toNat=j by omega]

theorem launch (w : Nat) :
    (∀i : Nat,seed w (↑i)=w.testBit i) ∧
    (∀i≥w,seed w (↑i)=false) ∧
    (∀i : Nat,5≤i → seed w (-1-↑(i+65 : Nat))=seed w (-1-↑i)) ∧
    ∀k,site (seed w) 0 (k+1)=gate (inputs (seed w) 0 k) ∧
      (inputs (seed w) 0 k).testBit 0=site (seed w) 0 k := by
  have a (i : Nat) : seed w (↑i)=w.testBit i := by rw [seed,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  refine ⟨a,?_,?_,feedback (wall _)⟩
  · intro i l
    rw [a]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt l Nat.lt_two_pow_self)
  intro i l
  rw [show (-1:Int)=0-1 by decide,wall,wall]
  exact periodic (by omega) l (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
