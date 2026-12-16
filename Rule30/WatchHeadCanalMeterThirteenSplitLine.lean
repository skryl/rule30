import Rule30.WatchHeadCanalMeterThirteenSplitResult

import Rule30.WatchHeadCanalMeterThirteenLinkResult

/-! A common ten-cell suffix sends both first-empty dates down an
arbitrarily long line. The date can also be changed by rewriting
the first generated slot alone at tick 4. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
open Packet
open Two (Data)
open Link (bearing near distance)

def packed (p : Data) := 0x28e0000+seed p
def Start (x : Row) (n : Nat) (p : Data) :=
  Lower x (bearing n) 11 ∧ Has x (bearing n+1) 26 (packed p)
def source (n : Nat) (p : Data) := lay (bearing n) 11 (packed p)
def path (x : Row) (n : Nat) (q : Data) (i : Nat) :=
  near (history (near x (bearing n)) q i) (-(bearing n))

def permitted (a u : Bool) := a=false ∨ u=true
def launch (u : Bool) := 142+13*u.toNat
def entry (n : Nat) (u : Bool) := launch u+129*distance n
def lap (n : Nat) (u : Bool) := Link.lap n+u.toNat
def arrival (n : Nat) (u : Bool) := bell u+1677*(n+1)

variable {x : Row} {p : Data} {n t : Nat}

theorem mounted (n : Nat) (p : Data) : Start (source n p) n p :=
  ⟨lower _ _ _,fun i _ => (upper _ _ _ i).symm⟩

theorem Start.localRow (h : Start x n p) : Split.Start (near x (bearing n)) p := by
  refine ⟨?_,?_⟩
  · intro i
    rw [near,show bearing n+(0-↑i)=bearing n-↑i by omega,h.1]
  have a : packed p%2^16=seed p := by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide
  intro i l
  rw [near,show bearing n+(1+↑i)=bearing n+1+↑i by omega,←a,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h.2 _ (by omega)

theorem Start.real (h : Start x n p) : path x n p=run x := by
  funext i j
  rw [path,h.localRow.genuine,Link.nearRun,near,near,show bearing n+(-bearing n+j)=j by omega]

theorem tail (x : Row) (n : Nat) (q : Data) (l : 4≤t) (i : Nat) :
    path x n q (t+i)=run (path x n q t) i := by
  rw [path,path,future _ _ l,Link.nearRun]

theorem moveLow {d : Int} (h : Lower x 0 t) : Lower (near x (-d)) d t := by
  intro i
  rw [near,show -d+(d-↑i)=0-↑i by omega,h]

theorem Start.initial (h : Start x n p) (q : Data) (l : t≤13) :
    Lower (path x n q t) (bearing n) (11+t) :=
  moveLow (h.localRow.flow _ (by have := range q;omega)).1

theorem Start.reassign (h : Start x n p) (q : Data) (i : Nat) (u : Covers q i) :
    readAt (fun j => near (path x n q j) (bearing n)) i=
      (current (choose p q i) i).tape := by
  have a : (fun j => near (path x n q j) (bearing n))=history (near x (bearing n)) q := by
    funext j z
    rw [near,path,near,show -bearing n+(bearing n+z)=z by omega]
  rw [a]
  exact h.localRow.assigned _ u

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
