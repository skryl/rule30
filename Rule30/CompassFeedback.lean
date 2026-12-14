import Rule30.CompassRestart

/-!
The old count and a raw switch select a new count. The same prepared
continuation works for both outcomes. One can run any further Compass
program on the returned signal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Motion (Left Tape)

def finish (q : Nat) := start q+838
def anchor (q : Nat) : Int := ↑(start q)-150
def arrive (q : Nat) (x : Row) := shift (run x (finish q)) (anchor q)
def prepare (p : Program) := arm (material p 0)
def initialRow (d : Bool) (q c : Nat) (p : Program) := source d q c (prepare p)

variable {p : Program} {d : Bool} {x : Row} {w : Tape} {q c n : Nat}

theorem source.armLeft (lo : 9*q+3≤c) :
    Left (run (source d q c (arm w)) (start q)) (latch q-1) (arm w) := by
  rw [latch,show (↑(start q):Int)-1-1=↑(start q)-2 by omega]
  exact source.prepared lo

theorem source.restart (lo : 9*q+3≤c) :
    Ready (answer d q c).toNat w (arrive q (source d q c (arm w))) := by
  have h := boot (source.armLeft (d:=d) (w:=w) lo)
  rw [source.value lo,resumed,← run_add,show latch q-149=anchor q by unfold latch anchor;omega] at h
  exact h

theorem source.set (lo : 9*q+3≤c) (b : Bool) :
    let u := run (source d q c (arm w)) (start q)
    Ready b.toNat w (resumed (applyBit u (latch q) b) (latch q)) :=
  boot_test (source.armLeft lo) b

theorem entered (lo : 9*q+3≤c) :
    Active p 0 (answer d q c).toNat (arrive q (initialRow d q c p)) :=
  source.restart lo

theorem resetTest (lo : 9*q+3≤c) (b : Bool) :
    let u := run (initialRow d q c p) (start q)
    Active p 0 b.toNat (resumed (applyBit u (latch q) b) (latch q)) :=
  source.set lo b

theorem route (lo : 9*q+3≤c) (n : Nat) :
    Active p n (count p (answer d q c).toNat n)
      (checkpoint (arrive q (initialRow d q c p)) n) :=
  (entered lo).orbit n

theorem visit (x : Row) (q n : Nat) (j : Int) :
    checkpoint (arrive q x) n j=run x (finish q+820*n) (anchor q+base n+j) := by
  rw [clock,arrive,run_add]
  have a := congrFun (move (run x (finish q)) (anchor q) (820*n)) (base n+j-820*n)
  rw [frame,shift,frame,
    show base n+j-820*n+↑(820*n:Nat)=base n+j by omega,
    show base n+j-820*n+anchor q+↑(820*n:Nat)=anchor q+base n+j by omega] at a
  exact a

theorem trace (d : Bool) (q c : Nat) (p : Program) (lo : 9*q+3≤c) (n : Nat) :
    let x := initialRow d q c p
    let k := count p (answer d q c).toNat n
    let b := anchor q+base n
    let t := finish q+820*n
    run x t (b-1)=(!p n) ∧ run x t (b+3)=decide (k=0) ∧
    (∀ j, 0≤j → j<gap k → run x t (b+j)=stock 0 j) ∧
    (k≠0 → run x t (b+202*k-2)=false ∧ stock 0 (202*k-2)=true) := by
  have a := route (d:=d) (p:=p) lo n
  dsimp only
  have r := a.command
  have z := a.1.zero
  rw [visit,show anchor q+base n+ -1=anchor q+base n-1 by omega] at r
  rw [visit] at z
  refine ⟨r,z,fun j hj lt => ?_,fun ne => ?_⟩
  · rw [← visit,a.1.1 j hj lt]
  have u := a.1.positive ne
  rw [visit,show anchor q+base n+(202*↑(count p (answer d q c).toNat n)-2)=
    anchor q+base n+202*↑(count p (answer d q c).toNat n)-2 by omega] at u
  exact u

theorem controlled (d : Bool) (q c : Nat) (p : Program) (lo : 9*q+3≤c) :
    let x := initialRow d q c p
    let t := delay q
    let b := anchor q
    run x t (↑t-1)=d ∧ run x t t=false ∧ run x t (↑t+1)=high q c ∧
    run x (t+1) t=answer d q c ∧
    run x (finish q) (b+3)=(!run x (t+1) t) ∧
    run x (finish q+820) (b-117)=(run x (t+1) t ^^ run x (finish q) (b-1)) := by
  obtain ⟨a,b,e,u⟩ := source.gate (d:=d) (y:=prepare p) lo
  refine ⟨a,b,e,u,?_,?_⟩
  · have v := (trace d q c p lo 0).2.1
    dsimp only [base,count] at v
    simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at v
    dsimp only [initialRow] at *
    rw [u,v]
    cases answer d q c <;> decide
  have v := (trace d q c p lo 0).1
  have r := (trace d q c p lo 1).2.1
  dsimp only [base,count] at v r
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at v
  rw [show anchor q+ -120*↑(1:Nat)+3=anchor q-117 by omega, Nat.mul_one] at r
  dsimp only [initialRow] at *
  rw [u,v,r]
  cases answer d q c <;> cases p 0 <;> decide

end Rule30.Rotor.Front.Pair.Compass.Port
