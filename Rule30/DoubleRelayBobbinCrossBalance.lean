import Rule30.DoubleRelayBobbinCrossInfinite
import Rule30.DoubleRelayBobbinCrossCancel

/-! In the multiplying table, normalize Y by its last packed multiplier.
The signed difference D = X - normalized Y obeys
2 D' = 5 a(p) D + p' - p. This isolates the actual packed instruction
selector even when the intermediate control is ignored. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false
set_option maxHeartbeats 500000

def right (s : State) := s.y/scale 3 s.p
def Whole (s : State) := s.y=scale 3 s.p*right s
def Ahead (d : Bool) (s : State) := if d then right s<s.x else s.x<right s
def width (d : Bool) (s : State) := if d then s.x-right s else right s-s.x
def offset (d p : Bool) := if d then p.toNat else (!p).toNat

theorem normalize (s : State) : right (turn free s)=expand s.p s.y := by
  rw [formulas,right]
  dsimp only
  exact Nat.mul_div_cancel_left _ (by unfold scale;split <;> decide)

theorem whole (s : State) : Whole (turn free s) := by
  rw [Whole,normalize,formulas]

theorem balance (s : State) :
    let t := turn free s
    2*t.x+5*s.y+s.p.toNat=2*right t+5*scale 3 s.p*s.x+t.p.toNat := by
  dsimp only
  rw [normalize,formulas]
  cases p : s.p <;> by_cases x : s.x%2=1 <;> by_cases y : s.y%2=1 <;>
    simp [rotate,expand,scale,x,y] <;> omega

theorem conserved (s : State) (d : Bool) (a : Whole s) (b : Ahead d s) :
    let t := turn free s
    Ahead d t ∧ width d s<width d t ∧
      2*width d t+offset d s.p=5*scale 3 s.p*width d s+offset d t.p := by
  have e := balance s
  dsimp only at e ⊢
  unfold Whole at a
  cases d <;> cases p : s.p <;> cases q : (turn free s).p <;>
    simp [Ahead,width,offset,scale,p,q] at a b e ⊢ <;> omega

theorem along (s : State) (d : Bool) (a : Whole s) (b : Ahead d s) (k : Nat) :
    Whole (state free s k) ∧ Ahead d (state free s k) ∧
    width d s+k≤width d (state free s k) := by
  induction k with
  | zero => exact ⟨a,b,Nat.le_refl _⟩
  | succ k ih =>
    have z := conserved _ _ ih.1 ih.2.1
    rw [successor]
    exact ⟨whole _,z.1,by have := z.2.1;omega⟩

theorem offsetChange (s t : State) (d : Bool)
    (a : Whole s) (b : Ahead d s) (u : Whole t) (v : Ahead d t)
    (p : t.p=s.p) (q : (turn free t).p=(turn free s).p) (z : Nat)
    (e : width d t=width d s+z) :
    2*width d (turn free t)=2*width d (turn free s)+5*scale 3 s.p*z := by
  have x := (conserved s d a b).2.2
  have y := (conserved t d u v).2.2
  rw [p,q,e,Nat.mul_add] at y
  omega

end Rule30.DoubleRelay.Bobbin.Cross
