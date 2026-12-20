import Rule30.GridRevisitPulse23LogicAdder

/-!
At each pulse boundary the actual end marker controls the next update
of the stored bit. These local wires are present even when the initial
input to the signed arithmetic program is unknown.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Door

def Wires (f : Nat → Bool) (e z : Bool) : Prop :=
  f 12=(e && !z) ∧ (f 10 || f 11)=(e || !z) ∧ f 17=e ∧ f 18=(!e) ∧
  f 19=(!z) ∧ f 20=(e==z) ∧ f 21=e

instance (f : Nat → Bool) (e z : Bool) : Decidable (Wires f e z) := by
  unfold Wires;infer_instance

def arrival (e : Bool) (m : Fin 3) : Trace := if e then mark m else clock.take 3
def report (t : Trace) (z : Bool) (r : Nat) :=
  Release.third (walk t (Bank.tile z) (r+1))

private theorem check : ∀e z : Bool,∀m : Fin 3,Wires (report (arrival e m) z) e z := by
  decide +kernel

variable {x : Tape} {n k j : Nat} {z : Bool} {v : List Op} {b : Bool} {a : Bank.Data}

private theorem localRead (h : Counts x n k) (w : Window x n 372 (Bank.tile z)) :
    Wires (fun r => passes x 3 (n+r)) (k==0) z := by
  obtain ⟨m,t⟩ := h
  have u : trace x n 3=arrival (k==0) m := by
    cases k with
    | zero =>
      rw [At,Twin.train,msize] at t
      exact t
    | succ k =>
      have g := (At.take (a:=clock) (b:=train clock (mark m) k) t).1
      exact (At.take (a:=clock.take 3) (b:=clock.drop 3)
        (by rw [List.take_append_drop];exact g : At x n (clock.take 3++clock.drop 3))).1
  have read (r : Nat) (l : r<372) :
      passes x 3 (n+r)=report (arrival (k==0) m) z r := by
    have g : Window x n (r+1) (Bank.tile z) := fun i hi => w i (by omega)
    exact congrArg Release.third (g.sweep u)
  unfold Wires
  dsimp only
  rw [read 12 (by decide),read 10 (by decide),read 11 (by decide),read 17 (by decide),
    read 18 (by decide),read 19 (by decide),read 20 (by decide),read 21 (by decide)]
  exact check _ _ _

theorem armed (h : Counts x n k) (d : drop x n=Bank.store a) (l : j≤k) :
    Wires (fun r => passes x (23*j+3) (n+r)) (j==k) (Release.bit (a 0) j) := by
  have f := Bank.field (Bank.partialUpdate h d l) 0
  have g := (Release.travel h (Bank.first d) l).1
  rw [show (j==k)=(k-j==0) by
    by_cases eq : j=k
    · subst j;simp
    rw [beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr (by omega : k-j≠0)]]
  simp only [passes_add]
  exact localRead g f

def ray (v : List Op) (r : Nat) := port v+r
def instant (v : List Op) (j : Nat) := bell v j 1
def read (v : List Op) (b : Bool) (a : Bank.Data) (j t r : Nat) :=
  Logic.raw (start b v a) (instant v j+t) (ray v r)

theorem pre (l : Legal v b.toNat) (a : Bank.Data) (u : j≤value v b.toNat) :
    Wires (read v b a j 0) (j==value v b.toNat) (Release.bit (a 0) j) := by
  obtain ⟨h,d⟩ := ready l a
  have g := armed h d u
  have e (r : Nat) (t : r<372) :
      read v b a j 0 r=passes (passes (start b v a) (cost v)) (23*j+3) (port v+r) := by
    have q := observe (start b v a) (depth v j 1+1) (cost v+(23*j+3)) (port v+r)
      (by unfold depth;omega) (by unfold depth;omega)
    rw [passes_add] at q
    simpa only [read,instant,bell,ray,Logic.raw,atTime,Cascade.frame,Nat.add_zero,Int.zero_add] using q
  unfold Wires
  rw [e 12 (by decide),e 10 (by decide),e 11 (by decide),e 17 (by decide),
    e 18 (by decide),e 19 (by decide),e 20 (by decide),e 21 (by decide)]
  exact g

end Door

end Rule30.Grid.Revisit.Pulse23
