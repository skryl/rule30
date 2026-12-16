import Rule30.CyclicScanTwinMap

/-! One fixed control half-line supports any sequence of simultaneous
pair maps. Both bits are observed at each regenerated Trio station. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
set_option Elab.async false

abbrev Code := Nat → Update
def budget (k : Nat) : Int := 232*↑k
def site (k : Nat) : Int := -75*↑k
def atRound (x : Row) (k : Nat) := after x (157*k) (site k)

def stack (p : Code) (n : Nat) (y : Row) : Nat → Row
  | 0 => y
  | k+1 => moduleTape (p n) true (stack p (n+1) y k)

def stock (p : Code) (n : Nat) : Row := fun i =>
  if i<0 then stack p n (fun _ => false) ((-i).toNat/232+1) i else false

def attach (y : Row) (z : Bits) (east : Row) : Row := fun i =>
  if i<0 then y i else if i<11 then (stored z.1 z.2 true).testBit i.toNat else east i

def seed (p : Code) := attach (stock p 0)

def eval (p : Code) (n : Nat) (z : Bits) : Nat → Bits
  | 0 => z
  | k+1 => p (n+k) (eval p n z k)

def Station (x y : Row) (z : Bits) := LeftEq x y ∧ Holds x z.1 z.2 true

variable {x y w : Row} {p : Code} {z : Bits} {n k : Nat}

theorem mounted (y : Row) (z : Bits) (east : Row) : Station (attach y z east) y z := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i l
  simp [attach,show ¬((i:Int)<0) by omega,show (i:Int)<11 by omega]

theorem stable (p : Code) (n a d : Nat) (x y : Row) (j : Int)
    (l : j<0) (u : -j≤232*↑a) (v : -j≤232*↑d) :
    stack p n x a j=stack p n y d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [stack,stack]
      have h : Pins (stack p (n+1) x a) (232*min a d) (stack p (n+1) y d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply preserves (p n) true h j _ l
      omega

theorem loaded (p : Code) (n : Nat) :
    LeftEq (stock p n) (moduleTape (p n) true (stock p (n+1))) := by
  intro j l
  rw [stock,if_pos l,stack]
  have h : Pins (stack p (n+1) (fun _ => false) ((-j).toNat/232))
      (232*((-j).toNat/232)) (stock p (n+1)) := by
    intro a u v
    rw [stock,if_pos v]
    exact stable _ _ _ _ _ _ _ v (by omega) (by omega)
  apply preserves (p n) true h j _ l
  omega

theorem atZero (x : Row) : atRound x 0=x := by
  funext i
  simp [atRound,after,site,view,run]

theorem atAdd (x : Row) (n k : Nat) : atRound x (n+k)=atRound (atRound x n) k := by
  rw [atRound,atRound,atRound,combine,Nat.mul_add,show site (n+k)=site n+site k by
    unfold site;omega]

theorem Station.step (h : Station x (moduleTape (p n) true y) z) :
    Station (atRound x 1) y (p n z) :=
  simultaneous (f:=p n) (s:=true) h.1 h.2

theorem Station.follow (h : Station x (stock p n) z) (k : Nat) :
    Station (atRound x k) (stock p (n+k)) (eval p n z k) := by
  induction k with
  | zero => rw [atZero];exact h
  | succ k ih =>
    rw [atAdd,eval,←Nat.add_assoc]
    exact Station.step (p:=p) (n:=n+k) ⟨ih.1.trans (loaded p (n+k)),ih.2⟩

theorem all (p : Code) (z : Bits) (e : Row) (k : Nat) :
    Station (atRound (seed p z e) k) (stock p k) (eval p 0 z k) := by
  have h := Station.follow (p:=p) (n:=0) (mounted (stock p 0) z e) k
  rwa [Nat.zero_add] at h

theorem observe (p : Code) (z : Bits) (e : Row) (k : Nat) :
    run (seed p z e) (157*k) (site k+10)=(eval p 0 z k).1 ∧
    run (seed p z e) (157*k) (site k+6)=(eval p 0 z k).2 ∧
    run (seed p z e) (157*k) (site k)=true ∧
    run (seed p z e) (157*k) (site k+8)=true := by
  have g := (all p z e k).2.atCells
  simpa only [atRound,after,view,Int.add_zero] using g

end Rule30.CyclicScan.Twin
