import Rule30.ForwardLoomBraidTwin110Pins

/-! Arbitrary interleavings. A single western program supports every
initial pair of raw cells and every eastern exterior. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing.Op (LeftEq Pins preserve)

inductive Cmd
  | logic (inv : Bool)
  | rule (m : Mode) (c : Bool)

def Cmd.ticks : Cmd → Nat
  | .logic _ => 16
  | .rule _ _ => 32

def Cmd.width : Cmd → Nat
  | .logic _ => 24
  | .rule _ _ => 51

def Cmd.load : Cmd → Row → Row
  | .logic inv => (mix inv).load
  | .rule m c => instruction m c

def Cmd.eval : Cmd → Data → Data
  | .logic inv => shift inv
  | .rule m c => fun s => turn m s c

def Cmd.runOn (d : Cmd) (x : Row) := view (run x d.ticks) (↑d.ticks-↑d.width)

theorem Cmd.go (d : Cmd) {x y : Row} {s : Data}
    (l : LeftEq x (d.load y)) (h : Holds x s) :
    LeftEq (d.runOn x) y ∧ Holds (d.runOn x) (d.eval s) := by
  cases d with
  | logic inv => exact short (b:=inv) l h
  | rule m c => exact (ordinary (m:=m) (c:=c) l h).2.2

theorem Cmd.retain (d : Cmd) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (d.load x) (24+k) (d.load y) := by
  cases d with
  | logic inv => exact preserve (safeMix inv) h
  | rule m c =>
    have r : Pins (instruction m c x) (23+(28+k)) (instruction m c y) :=
      preserve (Chain110.safeMiddle true) (preserve (safeLast m c) h)
    exact fun i u v => r i (by omega) v

structure Program where
  cmd : Nat → Cmd

namespace Program

def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (p.cmd n).load (p.build (n+1) k)
def deck (p : Program) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/24+1) i else false
def seed (p : Program) (s : Data) (east : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<12 then (stored s).testBit i.toNat else east i

def value (p : Program) (s : Data) (n : Nat) : Nat → Data
  | 0 => s
  | k+1 => (p.cmd (n+k)).eval (p.value s n k)
def ticks (p : Program) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => p.ticks n k+(p.cmd (n+k)).ticks
def width (p : Program) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => p.width n k+(p.cmd (n+k)).width
def site (p : Program) (n k : Nat) : Int := ↑(p.ticks n k)-↑(p.width n k)
def atTurn (p : Program) (x : Row) (n k : Nat) := view (run x (p.ticks n k)) (p.site n k)

theorem stable (p : Program) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤24*↑a) (v : -j≤24*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [build,build]
      have h : Pins (p.build (n+1) a) (24*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply (p.cmd n).retain h j _ l
      omega

theorem installed (p : Program) (n : Nat) :
    LeftEq (p.deck n) ((p.cmd n).load (p.deck (n+1))) := by
  intro j l
  rw [deck,if_pos l,build]
  have h : Pins (p.build (n+1) ((-j).toNat/24)) (24*((-j).toNat/24)) (p.deck (n+1)) := by
    intro a u v
    rw [deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply (p.cmd n).retain h j _ l
  omega

theorem again (p : Program) (x : Row) (n k : Nat) :
    p.atTurn x n (k+1)=(p.cmd (n+k)).runOn (p.atTurn x n k) := by
  funext i
  rw [atTurn,Cmd.runOn,atTurn,view_run,view,view,view,←run_add,site,site,ticks,width]
  congr 1 <;> omega

theorem follow (p : Program) {x : Row} (s : Data) (n k : Nat)
    (l : LeftEq x (p.deck n)) (h : Holds x s) :
    LeftEq (p.atTurn x n k) (p.deck (n+k)) ∧ Holds (p.atTurn x n k) (p.value s n k) := by
  induction k with
  | zero =>
    have e : p.atTurn x n 0=x := by funext i;simp [atTurn,site,ticks,width,view,run]
    rw [e]
    exact ⟨l,h⟩
  | succ k ih =>
    obtain ⟨r,g⟩ := ih
    rw [again,value]
    exact (p.cmd (n+k)).go (r.trans (p.installed (n+k))) g

theorem runAll (p : Program) (s : Data) (e : Row) (k : Nat) :
    let x := p.atTurn (p.seed s e) 0 k
    LeftEq x (p.deck k) ∧ Holds x (p.value s 0 k) := by
  have h : Holds (p.seed s e) s := by
    intro i l
    simp [seed,show ¬((i:Int)<0) by omega,show (i:Int)<12 by omega]
  have g := p.follow s 0 k (fun _ l => if_pos l) h
  rwa [Nat.zero_add] at g

theorem observe (p : Program) (s : Data) (e : Row) (k : Nat) :
    let x := run (p.seed s e) (p.ticks 0 k)
    (x (p.site 0 k+11),x (p.site 0 k+7))=p.value s 0 k :=
  (p.runAll s e k).2.read

end Program
end Rule30.ForwardLoom.Braid.Twin110
