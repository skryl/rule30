import Rule30.PentaTollSwiftBootPair
import Rule30.PentaTollSwiftHoldStation

/-! The menu is entirely on the west. Each prescribed group is
independent of the actual eastern orbit and the current phase.
Either type of load fixes all three physical register cells. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Rule30.Two.Feedback hiding period
open Five (packet Held)
open Chart (Pair)
open Routing.Op (LeftEq Pins)
set_option Elab.async false
set_option maxRecDepth 4000

def build (p : Program) (s : Menu) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => load p s n (build p s (n+1) k)

def supply (p : Program) (s : Menu) (n : Nat) : Row := fun j =>
  if j<0 then build p s n ((-j).toNat/139074+1) j else false

def row (p : Program) (s : Menu) : Row := fun j =>
  if j<0 then supply p s 0 j
  else if j<8 then (packet (face p s 0 (false,(s 0).getD false))).testBit j.toNat else false

def Ready (x : Row) (p : Program) (s : Menu) (n : Nat) (a : Pair) :=
  Held x (supply p s n) (face p s n a)
def Fits (x : Row) (p : Program) (s : Menu) := Ready x p s 0 (false,(s 0).getD false)

theorem stable (p : Program) (s : Menu) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build p s n u) (139074*k) (build p s n v) := by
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
        exact same p s n (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (s : Menu) (n k : Nat) :
    Pins (supply p s n) (139074*k) (build p s n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p s n ((-j).toNat/139074+1) k (min ((-j).toNat/139074+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem installed (p : Program) (s : Menu) (n : Nat) :
    LeftEq (supply p s n) (load p s n (supply p s (n+1))) := by
  intro j u
  let k := (-j).toNat/139074
  rw [supply,if_pos u,build]
  exact (same p s n (pins p s (n+1) k) j (by unfold k length;omega) u).symm

theorem seed (p : Program) (s : Menu) : Fits (row p s) p s := by
  rw [Fits,Ready]
  constructor
  · intro j u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

def wire (s : Menu) (x : Row) (j : Nat) := (s (j/3)).getD (Hold.wire x j)
def receive (p : Program) (s : Menu) (x : Row) (j : Nat) := (p j).active && wire s x j
def pair (x : Row) (p : Program) (s : Menu) (j : Nat) :=
  (carry (control p) (receive p s x) j,wire s x j)

private theorem select (a : Bool) (c d : Option Bool) (u v : Bool)
    (h : a=false → c=d) :
    c.getD (if a then u else v) =
      if a && c.isNone then u else c.getD (d.getD v) := by
  cases a with
  | false => rw [h rfl];cases d <;> rfl
  | true => cases c <;> rfl

theorem nextWire (s : Menu) (x : Row) (j : Nat) :
    wire s x (j+1)=if take s j then new (run x (length*j))
      else (s ((j+1)/3)).getD (wire s x j) := by
  rw [wire,wire,take,openGroup,Hold.nextWire]
  apply select
  intro a
  rw [fresh,decide_eq_false_iff_not] at a
  rw [show (j+1)/3=j/3 by omega]

variable {p : Program} {s : Menu} {x : Row}

theorem Ready.installed {n : Nat} {a : Pair} (h : Ready x p s n a) :
    Held x (load p s n (supply p s (n+1))) (face p s n a) :=
  ⟨h.base.trans (Boot.installed p s n),h.data⟩

theorem Fits.live (h : Fits x p s) (j : Nat) :
    Ready (run x (length*j)) p s j (pair x p s j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have r := effect (p:=p) (s:=s) (j:=j) (y:=supply p s (j+1)) (a:=pair x p s j) ih.installed
    rw [Nat.mul_succ,run_add,Ready,pair,carry,nextWire]
    exact r.restored

theorem Fits.effect (h : Fits x p s) (j : Nat) :
    Effect (run x (length*j)) (supply p s (j+1)) p s j (pair x p s j) :=
  Boot.effect (p:=p) (s:=s) (j:=j) (a:=pair x p s j) (h.live j).installed

theorem Fits.data (h : Fits x p s) (j : Nat) :
    run x (length*j) 4=(s (j/3)).getD (sample x (j/3)) := by
  have e := (h.live j).data 4 (by decide)
  have g : run x (length*j) 4=wire s x j := e.symm.trans (reads _ _ _)
  rw [g,wire,current]

end Rule30.Penta.Toll.Swift.Hold.Boot
