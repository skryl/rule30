import Rule30.PentaTollSwiftPair

/-! The western field is invariant under the choice of every
operand. Inputs may come from the actual east on every slot. -/
namespace Rule30.Penta.Toll.Swift
open Rule30.Two.Feedback hiding period
open Five (packet Held)
open Chart (Pair)
open Routing.Op (LeftEq Pins)
set_option Elab.async false

abbrev Program := Nat → Rule
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (p n).load (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/139074+1) j else false

def row (p : Program) (a : Five.State) : Row := fun j =>
  if j<0 then supply p 0 j else if j<8 then (packet a).testBit j.toNat else false

def Ready (x : Row) (p : Program) (n : Nat) (a : Pair) :=
  Held x (supply p n) (Eye.state a.1 a.2)

theorem stable (p : Program) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build p n u) (139074*k) (build p n v) := by
  induction k generalizing n u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 139074*(k+1)=139074+139074*k by omega]
        exact Rule.same (p n) (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (n k : Nat) :
    Pins (supply p n) (139074*k) (build p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p n ((-j).toNat/139074+1) k (min ((-j).toNat/139074+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem installed (p : Program) (n : Nat) :
    LeftEq (supply p n) ((p n).load (supply p (n+1))) := by
  intro j u
  let k := (-j).toNat/139074
  rw [supply,if_pos u,build]
  exact (Rule.same (p n) (pins p (n+1) k) j (by unfold k length;omega) u).symm

theorem seed (p : Program) : Ready (row p 0) p 0 (false,false) := by
  constructor
  · intro j u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]
  rfl

def contacts (x : Row) : Nat → Bool
  | 0 => false
  | j+1 => new (run x (length*j))

def carry (p : Program) (w : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => (p j).next (carry p w j,w j)

def receive (p : Program) (x : Row) (j : Nat) := (p (j-1)).admit && contacts x j

def pair (x : Row) (p : Program) (j : Nat) := (carry p (receive p x) j,receive p x j)
def Fits (x : Row) (p : Program) := Ready x p 0 (false,false)

variable {p : Program} {x : Row}

theorem Ready.installed {n : Nat} {a : Pair} (h : Ready x p n a) :
    Held x ((p n).load (supply p (n+1))) (Eye.state a.1 a.2) :=
  ⟨h.base.trans (Swift.installed p n),h.data⟩

theorem Fits.live (h : Fits x p) (k : Nat) :
    Ready (run x (length*k)) p k (pair x p k) := by
  induction k with
  | zero =>
    have a : pair x p 0=(false,false) := by simp [pair,carry,receive,contacts]
    rw [a];exact h
  | succ k ih =>
    have r := Rule.effect (c:=p k) (y:=supply p (k+1)) (p:=pair x p k) ih.installed
    have d : receive p x (k+1)=((p k).admit && new (run x (length*k))) := rfl
    rw [Nat.mul_succ,run_add,Ready,pair,carry,d]
    exact r.restored

theorem Fits.effect (h : Fits x p) (k : Nat) :
    Rule.Effect (run x (length*k)) (supply p (k+1)) (p k) (pair x p k) :=
  Rule.effect (p:=pair x p k) (h.live k).installed

theorem timestamp (x : Row) (j : Nat) (l : 0<j) :
    contacts x j=run x (length*j-344) 220 := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [contacts,new,←run_add,Nat.mul_succ,
      show length*j+length-344=length*j+138730 by unfold length;omega]

theorem Fits.data (h : Fits x p) (k : Nat) :
    run x (length*k) 4=receive p x k ∧
    run x (length*k) 5=carry p (receive p x) k := by
  have a := (h.live k).data
  have b : ∀q b,(packet (Eye.state q b)).testBit 4=b ∧
      (packet (Eye.state q b)).testBit 5=q := by decide +kernel
  exact ⟨(a 4 (by decide)).symm.trans (b _ _).1,(a 5 (by decide)).symm.trans (b _ _).2⟩

end Rule30.Penta.Toll.Swift
