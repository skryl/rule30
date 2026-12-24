import Rule30.CouplerStripeSelectBankVoteTriplePlan

/-! Three adjacent literal inputs followed by 000001 suffice.
The two extra cells covered by the four-tick light cone are free. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def code (c a b u v : Bool) := pack (32+64*u.toNat+128*v.toNat) c a b

def Port (x : Row) (i : Int) (c a b : Bool) := Select.Match x (i-2) (code c a b false false) 9

def Steps (b : Bool) := 2+2*b.toNat

def Pins (x : Row) (i : Int) (c a b : Bool) :=
  x (i-2)=c ∧ x (i-1)=a ∧ x i=b

variable {x : Row} {i : Int} {c a b u v : Bool}

theorem widen (g : Port x i c a b) :
    ∃u v,Select.Match x (i-2) (code c a b u v) 11 := by
  let u := x (i-2+9)
  let v := x (i-2+10)
  have z : ∀c a b u v : Bool,∀j : Fin 9,
      (code c a b u v).testBit j.val=(code c a b false false).testBit j.val := by decide +kernel
  have y : ∀c a b u v : Bool,
      (code c a b u v).testBit 9=u ∧ (code c a b u v).testBit 10=v := by decide +kernel
  refine ⟨u,v,?_⟩
  intro k l
  by_cases m : k<9
  · exact (g k m).trans (z c a b u v ⟨k,m⟩).symm
  obtain rfl|rfl : k=9 ∨ k=10 := by omega
  · exact (y c a b u v).1.symm
  exact (y c a b u v).2.symm

theorem pins (g : Port x i c a b) : Pins x i c a b ∧ x (i+1)=false := by
  have e : ∀c a b : Bool,
      (code c a b false false).testBit 0=c ∧ (code c a b false false).testBit 1=a ∧
      (code c a b false false).testBit 2=b ∧ (code c a b false false).testBit 3=false :=
    by decide +kernel
  obtain ⟨r,s,y,j⟩ := e c a b
  have w (n : Nat) (l : n<9) := g n l
  have d := w 0 (by decide)
  have h := w 1 (by decide)
  have m := w 2 (by decide)
  have z := w 3 (by decide)
  rw [show i-2+↑(0:Nat)=i-2 by omega] at d
  rw [show i-2+↑(1:Nat)=i-1 by omega] at h
  rw [show i-2+↑(2:Nat)=i by omega] at m
  rw [show i-2+↑(3:Nat)=i+1 by omega] at z
  exact ⟨⟨d.trans r,h.trans s,m.trans y⟩,z.trans j⟩

theorem table (c a b u v : Bool) :
    let f := Select.evolve (code c a b u v)
    (f 1).testBit 2=b ∧ (f 2).testBit 2=b ∧ (b=true → (f 3).testBit 2=false) ∧
    (f (Steps b)).testBit 0=target c a b ∧ (f (Steps b)).testBit 1=a ∧
    (f (Steps b)).testBit 2=b := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.Triple
