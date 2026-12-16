import Rule30.PentaTollSwiftHoldPair
import Rule30.PentaTollSwiftRun

/-! A fixed western schedule holds a real pickup in the packet
across two more Swift slot boundaries. The phase may change on
any of the three visits. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Rule30.Two.Feedback hiding period
open Five (packet Held)
open Chart (Pair)
open Routing.Op (LeftEq Pins)
set_option Elab.async false
set_option maxRecDepth 4000

def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => load p n (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/139074+1) j else false

def row (p : Program) : Row := fun j =>
  if j<0 then supply p 0 j else if j<8 then (packet 0).testBit j.toNat else false

def Ready (x : Row) (p : Program) (n : Nat) (a : Pair) := Held x (supply p n) (face p n a)
def Fits (x : Row) (p : Program) := Ready x p 0 (false,false)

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
        exact same p n (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (n k : Nat) :
    Pins (supply p n) (139074*k) (build p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p n ((-j).toNat/139074+1) k (min ((-j).toNat/139074+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem installed (p : Program) (n : Nat) :
    LeftEq (supply p n) (load p n (supply p (n+1))) := by
  intro j u
  let k := (-j).toNat/139074
  rw [supply,if_pos u,build]
  exact (same p n (pins p (n+1) k) j (by unfold k length;omega) u).symm

theorem seed (p : Program) : Fits (row p) p := by
  rw [Fits,Ready,face,show fresh 0=true by decide,cold]
  constructor
  · intro j u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]
  rfl

def wire (x : Row) (j : Nat) := contacts x (3*(j/3))
def control (p : Program) : Swift.Program := fun j => ⟨(p j).act,(p j).toggle,(p (j+1)).active⟩
def receive (p : Program) (x : Row) (j : Nat) := (p j).active && wire x j
def pair (x : Row) (p : Program) (j : Nat) := (carry (control p) (receive p x) j,wire x j)

theorem nextWire (x : Row) (j : Nat) :
    wire x (j+1)=if fresh (j+1) then new (run x (length*j)) else wire x j := by
  rw [wire,wire,fresh]
  split
  · rename_i l
    rw [decide_eq_true_eq] at l
    rw [show 3*((j+1)/3)=j+1 by omega,contacts]
  rename_i l
  rw [decide_eq_true_eq] at l
  rw [show (j+1)/3=j/3 by omega]

variable {p : Program} {x : Row}

theorem Ready.installed {n : Nat} {a : Pair} (h : Ready x p n a) :
    Held x (load p n (supply p (n+1))) (face p n a) :=
  ⟨h.base.trans (Hold.installed p n),h.data⟩

theorem Fits.live (h : Fits x p) (j : Nat) :
    Ready (run x (length*j)) p j (pair x p j) := by
  induction j with
  | zero =>
    have a : pair x p 0=(false,false) := rfl
    rw [a];exact h
  | succ j ih =>
    have r := effect (p:=p) (j:=j) (y:=supply p (j+1)) (a:=pair x p j) ih.installed
    rw [Nat.mul_succ,run_add,Ready,pair,carry,nextWire]
    exact r.restored

theorem Fits.effect (h : Fits x p) (j : Nat) :
    Effect (run x (length*j)) (supply p (j+1)) p j (pair x p j) :=
  Hold.effect (p:=p) (j:=j) (a:=pair x p j) (h.live j).installed

theorem Fits.data (h : Fits x p) (j : Nat) : run x (length*j) 4=wire x j := by
  have e := (h.live j).data 4 (by decide)
  exact e.symm.trans (reads _ _ _)

theorem Fits.triple (h : Fits x p) (k r : Nat) (l : r<3) :
    run x (length*(3*(k+1)+r)) 4=run x (417222*(k+1)-344) 220 := by
  rw [h.data,wire,show (3*(k+1)+r)/3=k+1 by omega,timestamp _ _ (by omega)]
  rw [show length*(3*(k+1))=417222*(k+1) by unfold length;omega]

end Rule30.Penta.Toll.Swift.Hold
