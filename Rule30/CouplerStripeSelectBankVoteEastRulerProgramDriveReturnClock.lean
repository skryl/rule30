import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturn

/-! A switch board starts at offset zero with the two free
literal pins. The initialization to its west is unrestricted.
At each sufficiently divisible return of the moving panel the
board has already delivered the same selector as a raw cell. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Cycle)
attribute [local irreducible] cell Switch.Register.right

def bits (n u : Nat) : List Bool := List.ofFn (fun i : Fin n => u.testBit (n-1-i.val))

@[simp] theorem length (n u : Nat) : (bits n u).length=n := by simp [bits]

def panel (op c : Bool) := code op false false c

def init (y : Row) (op c : Bool) (w : List Bool) : Row :=
  fun i => if 0≤i then (panel op c).testBit i.toNat
           else w[(-1-i).toNat]?.getD (y i)

structure Installed (x : Row) (op c : Bool) (w : List Bool) : Prop where
  controller : Suffix x 0 0 (panel op c)
  payload : Fits x 0 0 w

theorem setup (y : Row) (op c : Bool) (w : List Bool) : Installed (init y op c w) op c w := by
  constructor
  · intro i
    simp [cell,Rule30.run,init]
  intro i l
  unfold cell
  rw [Rule30.run,Int.natCast_zero,Int.add_zero,init,if_neg (by omega),
    show (-1-(0-1-↑i):Int).toNat=i by omega,List.getElem?_eq_getElem l]
  rfl

theorem outside (y : Row) (op c : Bool) (w : List Bool) :
    (∀i : Int,i< -↑w.length → init y op c w i=y i) ∧
    (∀i : Int,16<i → init y op c w i=false) := by
  constructor
  · intro i l
    rw [init,if_neg (by omega),List.getElem?_eq_none (by omega)]
    rfl
  intro i l
  rw [init,if_pos (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pins op false false c).1
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable {x : Row} {op c : Bool} {w : List Bool}
    (h : Installed x op c w)

theorem same (x : Row) (t : Nat) (i : Int) : cell x t i=right x t i := by
  unfold cell right
  rfl

theorem start (x : Row) (i : Int) : cell x 0 i=x i := by simp [cell,Rule30.run]

def date (n m : Nat) := 256*2^n*(m+1)

theorem large (n m : Nat) : 256≤date n m := by
  have z := Nat.mul_le_mul_left 256 (show 1≤2^n from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at z
  exact Nat.le_trans z (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

def blank : Pin := ⟨false,false⟩

include h

theorem quiet (t : Nat) (i : Int) (l : 16<i) : cell x t i=false := by
  induction t generalizing i with
  | zero =>
    have y := h.controller i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega] at y
    exact y.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pins op false false c).1
      (Nat.pow_le_pow_right (by decide) (by omega))))
  | succ t ih =>
    rw [update,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem empty (t n : Nat) : history x 17 t n=List.replicate n blank := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [history,ih,List.replicate_succ,pin,quiet h _ _ (by decide),quiet h _ _ (by decide)]
    rfl

theorem clock : Cycle x 0 256 := by
  have v := Drive.orbit (op:=op) (r:=⟨false,false,c⟩) h.controller 8
  rw [returnEight] at v
  intro i l
  have p := v i.toNat
  have q := h.controller i.toNat
  rw [show (0:Int)+↑i.toNat=i by omega] at p q
  rw [same] at p
  exact p.trans (q.symm.trans (start x i))

theorem recovered (m : Nat) (i : Int) (l : -↑w.length≤i) :
    cell x (date w.length m) i=cell x 0 i := by
  rw [start,same]
  exact ((clock h).extend w.length).times (m+1) i (by omega)

theorem matched (m : Nat) : Fits x (date w.length m) 0 w := by
  intro i l
  rw [recovered h m _ (by omega)]
  exact h.payload i l

theorem upper (m : Nat) :
    Fits x (date w.length m) 17 (bits 17 (panel op c)) := by
  intro j l
  rw [length] at l
  rw [recovered h m _ (by omega)]
  have z := h.controller (17-1-j)
  rw [show (0:Int)+↑(17-1-j:Nat)=17-1-↑j by omega] at z
  simpa only [bits,List.getElem_ofFn] using z

theorem incoming (m n : Nat) (l : n≤date w.length m) :
    history x 0 (date w.length m) n=scan (List.replicate n blank) (bits 17 (panel op c)) := by
  have p := path (upper h m) l
  rw [length,show (17:Int)-↑(17:Nat)=0 by decide,empty h] at p
  exact p

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
