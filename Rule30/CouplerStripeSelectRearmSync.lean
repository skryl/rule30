import Rule30.CouplerStripeSelectRearmField

/-! Any fourteen consecutive cells of the periodic exterior
determine the westward preimage pair, independently of the two
unknown eastern neighbors. Iterate this fact for a finite bound. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000
open Carrier (Agree)
open Switch.Register (right)

def pair (x : Row) (j : Int) := (x j,x (j+1))

def reverse (v : Bool) (p : Bool × Bool) := (v ^^ (p.1 || p.2),p.1)

def walk (y : Row) (j : Int) (q : Bool × Bool) : Nat → Bool × Bool
  | 0 => q
  | n+1 => reverse (y j) (walk y (j+1) q n)

theorem undo (x : Row) (j : Int) (n : Nat) :
    walk (right x 1) j (pair x (j+↑n)) n=pair x j := by
  induction n generalizing j with
  | zero => rw [Int.natCast_zero,Int.add_zero,walk]
  | succ n ih =>
    rw [walk,show j+↑(n+1:Nat)=j+1+↑n by omega,ih,
      show 1=0+1 by decide,Switch.Register.advance,Switch.Register.start]
    simp [reverse,pair,show j+1+1=j+2 by omega]

theorem matchWalk (x y : Row) (i j : Int) (q : Bool × Bool) (n : Nat)
    (h : ∀k : Nat,k<n → x (i+↑k)=y (j+↑k)) : walk x i q n=walk y j q n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have c := h 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero,Int.add_zero] at c
    rw [walk,walk,c,ih (i+1) (j+1)]
    intro k u
    rw [show i+1+↑k=i+↑(k+1:Nat) by omega,show j+1+↑k=j+↑(k+1:Nat) by omega,h _ (by omega)]

theorem sync (f : Bool) (j : Fin 36) (a b : Bool) :
    walk (ground f) j.val (a,b) 14=walk (ground f) j.val (false,false) 14 := by
  decide +revert +kernel

theorem forced (x : Row) (i j : Int) (f : Bool)
    (h : ∀k : Nat,k<14 → right x 1 (i+↑k)=ground f (j+↑k)) :
    pair x i=walk (ground f) (↑(j%36).toNat) (false,false) 14 := by
  let q := pair x (i+↑(14:Nat))
  have e := matchWalk (right x 1) (ground f) i (↑(j%36).toNat) q 14
    (fun k l => (h _ l).trans (same f _ _ (by omega)))
  rw [show q=pair x (i+↑(14:Nat)) by rfl,undo] at e
  exact e.trans (sync f ⟨(j%36).toNat,by omega⟩ _ _)

end Rule30.WriteChain.Select.Rearm
