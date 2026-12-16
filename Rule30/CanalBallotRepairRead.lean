import Rule30.CanalBallotRepairCircuit

/-! The live ports are consecutive tapes of the program (0,1,01).
At phase zero delete the leading zero optionally. At phase one
toggle the resulting singleton optionally. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen
open Cycle (slot pair solo)
set_option Elab.async false

def zero (x : Row) (d : Int) := slot (!x (d+26)) (x (d+25)) ++ [x (d+24)]
def one (x : Row) (d : Int) := [x (d+19)]
def two (x : Row) (d : Int) := slot (x (d+1)) (x (d+2))

def Show (y : Nat → Row) (d : Int) (t : Nat) (u v : Bool) :=
  zero (y t) d=(if u then solo else pair) ∧
  one (y (t+20)) d=[!(u ^^ v)] ∧
  two (y (t+96)) d=(if u=v then solo else [])

variable {x : Row} {d : Int} {u v : Bool} {i n : Nat}

theorem Ready.firstTape (h : Ready x d) (u : Bool) :
    firstRow x d u (d+26)=u ∧ zero (firstRow x d u) d=if u then solo else pair := by
  have a : x (d+26)=false := by
    rw [show d+26=d+1+↑(25:Nat) by omega,Train.low h (by decide)];decide
  have b : x (d+25)=false := by
    rw [show d+25=d+1+↑(24:Nat) by omega,Train.low h (by decide)];decide
  have c : x (d+24)=true := by
    rw [show d+24=d+1+↑(23:Nat) by omega,Train.low h (by decide)];decide
  simp [zero,firstRow,Gate.switch,a,b,c]
  cases u <;> rfl

theorem Ready.secondTape (h : Ready x d) (u v : Bool) :
    lastRow x d u v (d+19)=(!(u ^^ v)) := by
  rw [show d+19=d+1+↑(18:Nat) by omega,Train.low (h.last u v) (by decide)]
  cases u <;> cases v <;> decide

theorem Exit.tape (h : Exit x d u) : two x d=solo := by
  rw [two,h.pulse.now.2,show d+2=d+1+↑(1:Nat) by omega,
    Train.low h (by decide)]
  cases u <;> rfl

theorem Ready.empty (h : Ready x d) (u : Bool) :
    two (path x d u (!u) 96) d=[] := by
  have g (i : Nat) : Lower (run (lastRow x d u (!u)) i) d (65+i) := by
    induction i with
    | zero => exact (h.last u (!u)).1
    | succ i ih => exact ih.next (by simpa using (h.closed u).1 0 i)
  have b : path x d u (!u) 96 (d+1)=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have j : ¬hit (run (lastRow x d u (!u)) 76) d := by simpa using (h.closed u).1 0 76
    rw [show 96=20+76 by decide,after] at a
    exact j ⟨(g 76).current,a⟩
  simp [two,b,slot]

theorem Ready.show (h : Ready x d) (u v : Bool) :
    Show (path x d u v) d 0 u v := by
  refine ⟨(h.firstTape u).2,?_,?_⟩
  · change [lastRow x d u v (d+19)]=_
    rw [h.secondTape]
  by_cases p : u=v
  · subst v;rw [if_pos rfl];exact (h.emit u).2.tape
  rw [if_neg p,show v=(!u) by cases u <;> cases v <;> first | rfl | contradiction]
  exact h.empty u

/-- Any matched pair, including a pair of deliberate changes, can be
followed by one more test with the same full input aperture. -/
theorem Ready.reuse (h : Ready x d) (u : Bool) :
    Show (path x d u u) d 0 u u ∧ Pulse (path x d u u 96) d ∧
    Ready (path x d u u 258) (d-82) := ⟨h.show _ _,(h.emit u).2.pulse,(h.repeat u).2⟩

/-- The ordinary orbit has no prescribed final round. -/
theorem Ready.ordinary (h : Ready x d) (n : Nat) :
    Ready (run x (258*n)) (d-82*↑n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show 258*(n+1)=258*n+258 by omega,show d-82*↑(n+1:Nat)=d-82*↑n-82 by omega,
      run_add,←genuine _ (d-82*↑n)]
    exact (ih.repeat false).2

theorem Ready.forever (h : Ready x d) (n : Nat) :
    Show (run x) (d-82*↑n) (258*n) false false := by
  have a := (h.ordinary n).show false false
  rw [genuine] at a
  unfold Show
  rw [run_add x (258*n) 20,run_add x (258*n) 96]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
