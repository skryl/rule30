import Rule30.LampStopBorrow
import Rule30.Locality

/-!
A finite installation for any operand. The fitted strip depends only on
the input digits. Two additional sites hold the incoming state. All
other sites may be any row, including any fixed periodic backgrounds.
-/
namespace Rule30.LampStop.Borrow
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt realize read_realize recover)
open HiddenTile.Relay (put)

def tape (v : List Digit) : Tape := fun i => v[i]?.getD (false,false)

def setup (j : Int) (x : Row) (q : Digit) (v : List Digit) : Row := fun i =>
  if j-2*↑v.length≤i ∧ i<j then realize (tape v) (i-(j-1)) else
  if i=j then q.1 else if i=j+1 then q.2 else x i

private theorem shifted (x : Row) (r : Int) (t : Nat) (i : Int) :
    run (fun j => x (j-r)) t i=run x t (i-r) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-r=i-r-1 by omega,show i+1-r=i-r+1 by omega]

theorem ports (j : Int) (x : Row) (q : Digit) (v : List Digit) :
    readAt (setup j x q v) (j+1) 0=q := by
  simp [readAt,run,setup,show ¬j+1<j by omega,show j+1≠j by omega]

theorem operands (j : Int) (x : Row) (q : Digit) (v : List Digit) :
    Reads (setup j x q v) (j-1) 0 v := by
  intro t l
  rw [Nat.zero_add]
  have r (i : Int) (a : j-2-t≤i) (b : i≤j-1-t) :
      run (setup j x q v) t i=run (realize (tape v)) t (i-(j-1)) := by
    rw [←shifted]
    apply light_cone
    intro k lo hi
    rw [setup,if_pos (by omega)]
  have h : readAt (setup j x q v) (j-1) t=readAt (realize (tape v)) 0 t := by
    rw [readAt,readAt,r _ (by omega) (by omega),r _ (by omega) (by omega)]
    congr 2 <;> omega
  rw [h]
  have h₀ := read_realize (tape v) 0 t
  simpa [recover,tape,List.getElem?_eq_getElem l] using h₀

theorem outside (j : Int) (x : Row) (q : Digit) (v : List Digit)
    (i : Int) (h : i<j-2*↑v.length ∨ j+1<i) :
    setup j x q v i=x i := by
  rw [setup,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem flow_read (j : Int) (x : Row) (q : Digit) (v : List Digit) :
    Reads (setup j x q v) (j+1) 0 (q::flow q v) :=
  transmit (operands j x q v) (ports j x q v)

def load (j : Int) (x : Row) (g : Bool) (w : List Bool) : Row :=
  setup j x (g,false) (program w)

theorem input (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (t : Nat) (l : t<(program w).length) :
    readAt (load j x g w) (j-1) t=(program w)[t] := by
  simpa using operands j x (g,false) (program w) t l

theorem output (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (t : Nat) (l : t<(emit g w).length) :
    readAt (load j x g w) (j+1) t=(emit g w)[t] := by
  have h := flow_read j x (g,false) (program w)
  rw [serial g false (by simp) w] at h
  simpa using h t l

theorem replace (j : Int) (x : Row) (g : Bool) (w : List Bool) (b : Bool) :
    put (load j x g w) j b=load j x b w := by
  funext i
  by_cases h : i=j
  · subst i;simp [load,put,setup]
  simp [load,put,setup,h]

theorem finite (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (i : Int) (h : i<j-4*↑w.length ∨ j+1<i) :
    load j x g w i=x i :=
  outside j x _ _ i (by rw [program_length];omega)

end Rule30.LampStop.Borrow
