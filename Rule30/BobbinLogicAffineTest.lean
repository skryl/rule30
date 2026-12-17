import Rule30.BobbinLogicAffine

/-! A single test input forces a divisibility condition on any exact
register transfer, even with input-dependent layouts and duration. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
set_option Elab.async false

/-- A positive number of repeated highs per unit. The same constant
bounds this number and the total length of all the fixed words. -/
def Shows (B n : Nat) (s : State) :=
  ∃p g, 0<g.rate ∧ g.rate≤B ∧ (g.eval 0).length≤B ∧ s=input p g n

def Reaches (B H n m : Nat) :=
  ∃s k,Shows B n s ∧ k≤H ∧ Shows B m (turns s k)

private theorem unique {x y a b t : Nat} (l : a<t) (r : b<t)
    (g : x*t+a=y*t+b) : x=y ∧ a=b := by
  have e : (x*t+a)%t=(y*t+b)%t := congrArg (· % t) g
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at e
  rw [e] at g
  exact ⟨Nat.mul_right_cancel (by omega) (Nat.add_right_cancel g),e⟩

/-- Test at N = 5^r d t and demand M + b = e t. The output layout
has slope A. The test forces both d ∣ A e and an intercept allowance
of at least A b. The number of allowed layouts need not be given. -/
theorem rigid {B H r d t m b e : Nat} (time : H ≤ r+r/2) (margin : 2^H*B+B*b<t)
    (target : m+b=e*t) (hit : Reaches B H (5^r*(d*t)) m) :
    ∃A, 0<A ∧ A≤B ∧ A*b≤B ∧ d ∣ A*e := by
  obtain ⟨_,k,⟨p,g,_,_,a,rfl⟩,l,q,f,pos,few,c,eq⟩ := hit
  obtain ⟨x,y,bound,h⟩ := affine p g l time
  have line := h (d*t)
  rw [eq,input] at line
  change (f.eval m).length=_ at line
  rw [size,←Nat.mul_assoc] at line
  have bnd := Nat.le_trans bound (Nat.mul_le_mul_left (2^H) a)
  have small := Nat.mul_le_mul_right b few
  have big := Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : 0<2) (n:=H))
  have z : x*d*t+(y+f.rate*b)=f.rate*e*t+(f.eval 0).length := by
    rw [Nat.mul_assoc f.rate,←target,Nat.mul_add]
    omega
  obtain ⟨u,v⟩ := unique (by omega) (by omega) z
  exact ⟨f.rate,pos,few,by omega,⟨x,by rw [←u,Nat.mul_comm]⟩⟩

def point (B H b : Nat) := 2^H*B+B*b+1

theorem decrement {B H b : Nat} (extra : B<b) (e : b ≤ 5^H*point B H b) :
    ¬Reaches B H (5^H*point B H b) (5^H*point B H b-b) := by
  intro h
  have a : Reaches B H (5^H*(1*point B H b)) (5^H*point B H b-b) := by
    rwa [Nat.one_mul]
  obtain ⟨A,p,_,k,_⟩ := rigid (H:=H) (r:=H) (by omega) (Nat.lt_succ_self _) (Nat.sub_add_cancel e) a
  exact Nat.not_le_of_gt extra (Nat.le_trans (Nat.le_mul_of_pos_left b p) k)

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
