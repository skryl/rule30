import Rule30.CouplerStripeSelectGateWall

/-! Give a finite eastern state its specified initial value and give the lower segment an arbitrary prescribed value at a later time. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def splice (y x : Row) (j : Int) (t : Nat) : Row :=
  fun k => if k<j then y k else right x t k

def prior (y x : Row) (j a : Int) (t : Nat) :=
  Code.rewind (splice y x j t) a t

theorem bound {x : Row} {a j : Int} (e : Shared a x blanks) (l : j≤a)
    (y : Row) (t : Nat) : Shared a (splice y x j t) blanks := by
  intro k u
  rw [splice,if_neg (by omega),e.after t k u,fixed]

theorem high {x : Row} {a j : Int} (e : Shared a x blanks) (l : j≤a)
    (y : Row) (t : Nat) : Shared j (prior y x j a t) x := by
  have f := bound e l y t
  unfold prior
  apply Code.recover (a:=a) t
  · intro k u
    rw [Code.still f _ k u,e _ u]
  intro k u
  rw [Code.restore f,splice,if_neg (by omega)]

theorem low {x : Row} {a j : Int} (e : Shared a x blanks) (l : j≤a)
    (y : Row) (t : Nat) : Lower (right (prior y x j a t) t) y j := by
  intro k _ u
  rw [prior,Code.restore (bound e l _ _),splice,if_pos u]

def literal (j : Int) (v : Nat) : Row := fun k =>
  if k<j then false else v.testBit (k-j).toNat

theorem cells (j : Int) (v w : Nat) : Match (literal j v) j v w := by
  intro k _
  rw [literal,if_neg (by omega),show (j+↑k-j).toNat=k by omega]

theorem blank (j : Int) {v w : Nat} (e : v<2^w) :
    Shared (j+↑w) (literal j v) blanks := by
  intro k u
  rw [literal,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (show w≤(k-j).toNat by omega)))

def four (y : Row) (i : Int) (f : Table) :=
  prior y (literal i (baseline f)) i (i+↑(10:Nat)) 4

theorem shortBase (f : Table) : baseline f<2^10 :=
  Nat.mod_lt _ (by decide)

theorem fourReady (y : Row) (i : Int) (f : Table) : Wall f (four y i f) i := by
  have h : Match (four y i f) i (baseline f) 10 := by
    intro k u
    rw [four,high (j:=i) (blank i (shortBase f)) (by omega) _ _ _ (by omega),cells i _ 10 k u]
  intro t u
  exact points h t (by omega)

end Rule30.WriteChain.Select.Gate
