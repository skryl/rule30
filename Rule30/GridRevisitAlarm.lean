import Rule30.GridRevisitStation
import Rule30.HiddenTileTurnCode

/-!
For any finite sequence of valid population instructions the last
return can feed the same continuously watched 193-cell detector.
Its sites and both periodic exteriors are independent of the program.
The installer uses only the bits, opcodes, lengths and given floors.
-/
namespace Rule30.Grid.Revisit.Threshold.Finite
open HiddenTile
open Fir (view)
open Restart (Past Bits base)
open Register (detector)

def valid (rs : List Job) := ∀a∈rs, a.valid

def time : List Job → Nat
  | [] => 0
  | a::rs => a.duration+time rs

def load (y : Row) : List Job → Row
  | [] => y
  | a::rs => a.load (load y rs)

def eval (b : Bool) : List Job → Bool
  | [] => b
  | a::rs => eval (a.step b) rs

variable {x y : Row} {b : Bool} {rs : List Job} {n : Nat}

theorem across (v : valid rs) (h : At x b (load y rs)) :
    At (run x (time rs)) (eval b rs) y := by
  induction rs generalizing x b with
  | nil => exact h
  | cons a rs ih =>
    have z := v a (by simp)
    rw [load] at h
    rw [eval,time,run_add]
    exact ih (fun u hu => v u (by simp [hu])) (h.advance z)

def State (x : Row) (n : Nat) (b : Bool) (rs : List Job) :=
  At (view x (Turn.port n)) b (load (view (Turn.dock n) (Turn.port n)) rs)

theorem State.restored (h : State x n b rs) (v : valid rs) :
    run x (time rs) (Turn.port n)=eval b rs ∧
    ∀i, i<Turn.port n → run x (time rs) i=Turn.dock n i := by
  have q := across v h
  rw [Fir.view_run] at q
  constructor
  · simpa only [view,Int.add_zero] using q.bit
  intro i hi
  have z := q.west (i-Turn.port n) (by omega)
  rwa [view,view,show Turn.port n+(i-Turn.port n)=i by omega] at z

def margin (t : Nat) := (11*t+9)/10+80

theorem State.alarm (h : State x n b rs) (v : valid rs) (m : margin (time rs)≤n) (t : Nat) :
    detector.fires (run x t) ↔ t=Turn.report n (time rs) ∧ eval b rs=true := by
  have q := h.restored v
  apply Turn.alarm _ (by unfold margin at m;omega)
  rw [run_add,←q.1]
  exact Turn.docked q.2

private theorem backwards : ∀a b c d e f p : Bool,
    localRule a b c=(!p) → localRule b c d=p →
    localRule c d e=(!p) → localRule d e f=p → a=p := by decide

/-- A sufficient alternating region at the end implies an alternating
region in the original row. No inverse choices need to be supplied. -/
theorem earlier {j : Int} {t : Nat} (h : Past (run x t) j) : Past x (j-4*↑t) := by
  induction t generalizing j with
  | zero => simpa using h
  | succ t ih =>
    rw [show j-4*↑(t+1:Nat)=j-4-4*↑t by omega]
    apply ih
    intro i hi
    have z (k : Int) (q : i+1≤k) (l : k≤i+4) :
        localRule (run x t (k-1)) (run x t k) (run x t (k+1))=decide (k%2=0) :=
      h k (by omega)
    have p : decide ((i+1)%2=0)=(!decide (i%2=0)) := by
      by_cases c : i%2=0
      · rw [decide_eq_true c,decide_eq_false (by omega)];rfl
      rw [decide_eq_false c,decide_eq_true (by omega)];rfl
    have a := z (i+1) (by omega) (by omega)
    have b := z (i+2) (by omega) (by omega)
    have c := z (i+3) (by omega) (by omega)
    have d := z (i+4) (by omega) (by omega)
    rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,p] at a
    rw [show i+2-1=i+1 by omega,show i+2+1=i+3 by omega,show (i+2)%2=i%2 by omega] at b
    rw [show i+3-1=i+2 by omega,show i+3+1=i+4 by omega,show (i+3)%2=(i+1)%2 by omega,p] at c
    rw [show i+4-1=i+3 by omega,show (i+4)%2=i%2 by omega] at d
    exact backwards _ _ _ _ _ _ _ a b c d

def board (n : Nat) (b : Bool) (rs : List Job) : Row := fun i =>
  if i<Turn.port n then load (view (Turn.dock n) (Turn.port n)) rs (i-Turn.port n) else b

theorem ready (n : Nat) (b : Bool) (rs : List Job) : State (board n b rs) n b rs := by
  constructor
  · rw [view,Int.add_zero,board,if_neg (by omega)]
  intro i hi
  rw [view,board,if_pos (by omega),show Turn.port n+i-Turn.port n=i by omega]

theorem outer (n : Nat) (b : Bool) (v : valid rs) :
    Past (board n b rs) (base (Turn.extent n (time rs))) := by
  have g : Past (run (board n b rs) (time rs)) (base (Turn.extent n 0)) := by
    intro i hi
    rw [((ready n b rs).restored v).2 _ (by unfold base at hi;unfold Turn.port Buffer.center;omega)]
    exact Turn.lower n i hi
  rw [show base (Turn.extent n (time rs))=base (Turn.extent n 0)-4*↑(time rs) by
    unfold base Turn.extent;omega]
  exact earlier g

def code (f : Bits → List Job) :=
  Restart.install (fun w => Turn.extent (margin (time (f w.tail))) (time (f w.tail)))
    (fun w => Turn.port (margin (time (f w.tail)))+1)
    (fun w => board (margin (time (f w.tail))) (w.headD false) (f w.tail))

theorem installed (f : Bits → List Job) (w : Bits) (b : Bool) (v : valid (f w)) :
    State ((code f).row (b::w)) (margin (time (f w))) b (f w) := by
  let n := margin (time (f w))
  have p : ∀i, i<Turn.port n+1 → (code f).row (b::w) i=board n b (f w) i :=
    Restart.installed
      (size:=fun u => Turn.extent (margin (time (f u.tail))) (time (f u.tail)))
      (endAt:=fun u => Turn.port (margin (time (f u.tail)))+1)
      (row:=fun u => board (margin (time (f u.tail))) (u.headD false) (f u.tail))
      (w:=b::w) (outer n b v)
  change State _ n b _
  constructor
  · rw [view,p _ (by omega),board,if_neg (by omega)]
  intro i hi
  rw [view,p _ (by omega),board,if_pos (by omega),show Turn.port n+i-Turn.port n=i by omega]

theorem correct (f : Bits → List Job) (w : Bits) (b : Bool) (v : valid (f w)) (t : Nat) :
    detector.fires (run ((code f).row (b::w)) t) ↔
      t=Turn.report (margin (time (f w))) (time (f w)) ∧ eval b (f w)=true :=
  (installed f w b v).alarm v (Nat.le_refl _) t

end Rule30.Grid.Revisit.Threshold.Finite
