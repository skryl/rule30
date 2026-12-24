import Rule30.CouplerStripeSelectBankVoteEastBitWire

/-! The live CNOT output travels to depth 18 of the
receiver without a polarity change. Its neighboring control
is the complement of b. Their OR computes NAND of b and K. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def nand (b k : Bool) := !(b && k)

def Unmasked (x : Row) (s u : Nat) :=
  s<u ∧ ∀y,Shared (-17) y (right x s) → right y (u-s) (-18)=y (-18)

structure Receive (x : Row) (s : Nat) (b k z : Bool) : Prop where
  clear : ∀i : Int,-15≤i → i<0 → right x s i=false
  first : right x s (-16)=(!b)
  second : right x s (-17)=(!b)
  third : right x s (-18)=(b ^^ k)
  target : right x s (-19)=(z ^^ b)
  enable : Rise.test x s 8=nand b k
  write : right x (s+1) (-19)=(z ^^ b ^^ nand b k)

variable {x : Row} {b : Bool} {t : Nat}

theorem receive (h : Active x b t) :
    Receive x (t+(date+date)) b (right x t (-18)) (right x t (-19)) := by
  obtain ⟨p,q,u,v⟩ := candidates (receiver b)
  have y := (copyAt h (date+date) (-17) (by decide)).trans q
  have z : right x (t+(date+date)) (-18)=(b ^^ right x t (-18)) := by
    rw [Switch.Register.add,bit18 h.now,u]
  have e : right x (t+(date+date)) (-19)=(right x t (-19) ^^ b) := by
    rw [Switch.Register.add]
    exact mask h.now v (zero b).1
  have d : Rise.test x (t+(date+date)) 8=nand b (right x t (-18)) := by
    rw [Rise.test,Rise.primary,Rise.secondary,show Depth.slot 8-1= -18 by decide,
      show Depth.slot 8= -17 by decide,y,z]
    exact (show ∀a b : Bool,(!a || (a ^^ b))=nand a b by decide) _ _
  refine ⟨?_,(copyAt h _ _ (by decide)).trans p,y,z,e,d,?_⟩
  · intro i l r
    rw [copyAt h _ _ (by omega)]
    have c : Depth.spot (next b) false< -15 := by cases b <;> decide
    exact (second b).gap.clear _ (by omega) r
  have m := Rise.instant x (t+(date+date)) 8
  rw [d,Rise.target,Rise.target,show Depth.slot 8-2= -19 by decide,e] at m
  exact m

theorem unmasked (h : Active x b t) : Unmasked x (t+date+14) (t+(date+date)) := by
  let s := t+date+14
  let u := t+(date+date)
  have p : s<u := by unfold s u date;omega
  refine ⟨p,?_⟩
  intro y g
  have f := Switch.Register.flip (i:=-18) (x:=y) (y:=right x s)
    (fun _ l => g _ (by omega)) (u-s)
  rw [←Switch.Register.add,show s+(u-s)=u by omega] at f
  unfold u s at f
  rw [(wire h).cell,(receive h).third,Bool.xor_left_inj] at f
  exact f

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
