import Rule30.LampStopBorrowTripleInstruction

/-!
Every program prefix ends at a fully initialized port for the
unconsumed suffix. The intercept changes at arithmetic queries. All
times, locations and input lengths are independent of the live control.
-/
namespace Rule30.LampStop.Borrow.Triple.Chain
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def code : List Job → List Digit → List Digit
  | [],v => v
  | a::p,v => a.emit (code p v)

def ticks (p : List Job) := (p.map Job.ticks).sum
def drift (p : List Job) := (p.map Job.shift).sum
def width (p : List Job) := (p.map Job.cost).sum
def seam (j : Int) (p : List Job) := j+drift p-↑(ticks p)
def eval : Bool → List Job → Bool
  | c,[] => c
  | c,a::p => eval (a.value c) p
def row (j : Int) (x : Row) (c : Bool) (p : List Job) (v : List Digit) :=
  setup j x (false,c) (code p v)

@[simp] theorem size (p : List Job) (v : List Digit) : (code p v).length=width p+v.length := by
  induction p with
  | nil => simp [code,width]
  | cons a p ih =>
    rw [code,Job.size,ih]
    simp [width,Nat.add_assoc]

theorem append (p u : List Job) (v : List Digit) : code (p++u) v=code p (code u v) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,code,ih,code]

variable {x : Row} {j : Int} {c : Bool} {v : List Digit} {p u : List Job}

theorem initialized (j : Int) (x : Row) (c : Bool) (p : List Job) (v : List Digit) :
    Port (row j x c p v) j c (code p v) :=
  Port.load _ _ _ _

theorem finite (j : Int) (x : Row) (c : Bool) (p : List Job) (v : List Digit)
    (i : Int) (h : i<j-2*↑(width p+v.length) ∨ j+1<i) : row j x c p v i=x i :=
  outside _ _ _ _ _ (by rw [size];exact h)

theorem step (a : Port x j c (code p v)) :
    Port (run x (ticks p)) (seam j p) (eval c p) v := by
  induction p generalizing x j c with
  | nil => simpa [ticks,seam,drift,eval,run,code] using a
  | cons d p ih =>
    have f := ih (Job.go (a:=d) a)
    have t : ticks (d::p)=d.ticks+ticks p := by simp [ticks]
    have k : seam j (d::p)=seam (j+d.shift-↑d.ticks) p := by
      simp [seam,drift,ticks];omega
    rw [t,k,run_add,eval]
    exact f

theorem reach (a : Port x j c (code (p++u) v)) :
    Port (run x (ticks p)) (seam j p) (eval c p) (code u v) := by
  rw [append] at a
  exact step a

theorem result (a : Port x j c (code p v)) :
    run x (ticks p) (seam j p+1)=eval c p :=
  (step a).state

theorem checkpoint (j : Int) (x : Row) (c : Bool) (p u : List Job) (v : List Digit) :
    let y := run (row j x c (p++u) v) (ticks p)
    y (seam j p+1)=eval c p ∧ y=row (seam j p) y (eval c p) u v := by
  have f := reach (p:=p) (u:=u) (initialized j x c (p++u) v)
  exact ⟨f.state,f.exact⟩

theorem change (a : Port x j c (code (p++u) v)) (b : Bool) :
    let y := run x (ticks p)
    let z := put y (seam j p+1) b
    y (seam j p+1)=eval c p ∧ Port z (seam j p) b (code u v) ∧
    run z (ticks u) (seam (seam j p) u+1)=eval b u :=
  ⟨(reach a).state,(reach a).write b,result ((reach a).write b)⟩

end Rule30.LampStop.Borrow.Triple.Chain
