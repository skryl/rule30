import Rule30.CouplerStripeSelectBankVoteFlowResult

/-! The physical Toffoli inputs on the open tick are c, a, b
from west to east. Three preceding cells in the finite seed are
expressed in those coordinates. No cell is edited after loading. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def target (c a b : Bool) := c ^^ (a && b)

def pack (h : Nat) (c a b : Bool) := 8*h + c.toNat + 2*a.toNat + 4*b.toNat

def slate (c a b : Bool) :=
  pack (Depth.headWord true false) (c ^^ (a || !b)) (a ^^ !b) (!b)

def call (c a b : Bool) :=
  pack (Depth.headWord true true) (c ^^ (a || b)) (!a) (!b)

def half (c a b : Bool) :=
  pack (Depth.middle true false) (c ^^ (a || !b)) a (!b)

def late (c a b : Bool) :=
  pack (Depth.middle true true) (c ^^ (!a && !b)) (!a ^^ b) b

def Packed (x : Row) (w : Nat) := ∀i : Nat,x (-7+↑i)=w.testBit i

def Cells (x : Row) (c a b : Bool) := x (-7)=c ∧ x (-6)=a ∧ x (-5)=b

def seed (c a b : Bool) : Row := fun i =>
  if -7≤i then (slate c a b).testBit (i+7).toNat else false

theorem initial (c a b : Bool) : Packed (seed c a b) (slate c a b) := by
  intro i
  rw [seed,if_pos (by omega),show (-7+↑i+7:Int).toNat=i by omega]

theorem read {x : Row} {h : Nat} {c a b : Bool} (g : Packed x (pack h c a b)) :
    Cells x c a b := by
  have e : ∀h : Nat,∀c a b : Bool,pack h c a b%8=c.toNat+2*a.toNat+4*b.toNat := by
    intro h u v w
    unfold pack
    cases u <;> cases v <;> cases w <;> simp <;> omega
  have t : ∀u v w : Bool,
      (u.toNat+2*v.toNat+4*w.toNat).testBit 0=u ∧
      (u.toNat+2*v.toNat+4*w.toNat).testBit 1=v ∧
      (u.toNat+2*v.toNat+4*w.toNat).testBit 2=w := by decide +kernel
  have l (i : Nat) (p : i<3) :
      x (-7+↑i)=(c.toNat+2*a.toNat+4*b.toNat).testBit i := by
    rw [g,←e h c a b,show 8=2^3 by decide,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]
  obtain ⟨u,v,w⟩ := t c a b
  exact ⟨(l 0 (by decide)).trans u,(l 1 (by decide)).trans v,(l 2 (by decide)).trans w⟩

theorem reply (c a b : Bool) :
    slate c (!a) (!b)=pack (Depth.headWord true false) (target c a b ^^ !a) (a ^^ !b) b := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.Triple
