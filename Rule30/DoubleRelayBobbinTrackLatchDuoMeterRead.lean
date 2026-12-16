import Rule30.ForwardLoomEchoGap

/-! One raw cell per tick. Four successive matches force both
observed columns at the first tick, on every Rule 30 row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
open Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.ForwardLoom.Echo (reading)
set_option Elab.async false

def right (q : Nat) : Bool := (1830 : Nat).testBit (q%11)
def probe (q : Nat) : Int := if right q then 7 else 6
def expected (q : Nat) : Bool := decide (q%11≠3 ∧ q%11≠6)
def model (q : Nat) := (bit (44+39*↑(q%11)),bit (45+39*↑(q%11)))
def good (q : Nat) (l r : Bool) := (if right q then r else l)=expected q

instance (q : Nat) (l r : Bool) : Decidable (good q l r) := by unfold good;infer_instance

theorem cycle (q : Nat) : model (q+11)=model q := by simp [model]

theorem routine (q : Nat) : good q (model q).1 (model q).2 := by
  have h : ∀i : Fin 11,good i.val (model i.val).1 (model i.val).2 := by decide +kernel
  have z := h ⟨q%11,by omega⟩
  simpa [good,model,right,expected] using z

/-- Only this implication about the local update is needed. -/
private theorem follows (x : Row) (t : Nat) :
    run x t 7=true → run x (t+1) 7=(!run x t 6) := by
  intro h
  rw [run,step,h,show (7:Int)-1=6 from rfl]
  cases run x t 6 <;> rfl

set_option maxHeartbeats 2000000 in
private theorem right_table :
    ∀q : Fin 11,∀l r a b c d : Bool,good q.val l r → good (q.val+1) a b →
    good (q.val+2) c d → (r=true → b=(!l)) → (b=true → d=(!a)) → r=(model q.val).2 := by
  decide +kernel

private theorem left_table :
    ∀q : Fin 11,∀l : Bool,good q.val l (model q.val).2 →
    ((model q.val).2=true → (model (q.val+1)).2=(!l)) → l=(model q.val).1 := by
  decide +kernel

def OK (x : Row) (q t : Nat) := run x t (probe q)=expected q

variable {x : Row} {q t : Nat}

theorem ok (h : OK x q t) : good q (run x t 6) (run x t 7) := by
  unfold OK probe at h
  unfold good
  split <;> split at h <;> first | exact h | contradiction

private theorem two (h : OK x q t) (a : OK x (q+1) (t+1))
    (b : OK x (q+2) (t+2)) : run x t 7=(model q).2 := by
  have g := right_table ⟨q%11,by omega⟩ (run x t 6) (run x t 7) (run x (t+1) 6)
    (run x (t+1) 7) (run x (t+2) 6) (run x (t+2) 7)
  simp only [good,right,expected,model,Nat.mod_mod,show (q%11+1)%11=(q+1)%11 by omega,
    show (q%11+2)%11=(q+2)%11 by omega] at g
  exact g (ok h) (ok a) (ok b) (follows _ t) (follows _ (t+1))

theorem determined (h : OK x q t) (a : OK x (q+1) (t+1))
    (b : OK x (q+2) (t+2)) (c : OK x (q+3) (t+3)) :
    reading x 6 t=model q := by
  have v := two h a b
  have u := two a b c
  refine Prod.ext ?_ v
  have g := left_table ⟨q%11,by omega⟩ (run x t 6)
  simp only [good,right,expected,model,Nat.mod_mod,show (q%11+1)%11=(q+1)%11 by omega] at g
  have f := follows x t
  rw [v,u] at f
  have p := ok h
  rw [v] at p
  exact g p f

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
