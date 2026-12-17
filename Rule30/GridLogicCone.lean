import Rule30.GridProductPipeline
import Rule30.CompassPlane

/-!
Each bit of the packed row follows its own Rule 30 execution.
Take one lane per Boolean function, hold the four raw data bits
fixed during a check, and evolve the full light cones in parallel.
-/
namespace Rule30.Grid.Logic
open Plan.Packed (ones ones_bit bit update update_bit)
open Rotor.Front.Pair.Compass.Four (joinBit stripe sweep)
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)

def lanes := 65536
abbrev Key := Fin 65536
abbrev Input := Fin 16
abbrev Library := Nat → Nat

def value (k : Key) (s : Input) := k.val.testBit s.val
def packet (s : Input) : Data :=
  ⟨s.val.testBit 0,s.val.testBit 1,s.val.testBit 2⟩

/-- The function key appears only in the choice of the program
cells. The four data bits precede that program in the incoming tape. -/
def tape (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits) : Digits :=
  fun i => if i=0 then s.val.testBit 3 else
    if i≤d then (p (i-1)).testBit k.val else w (i-d-1)

def board (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits) :=
  install 0 (packet s) (tape p d k s w)

def fill (v : Bool) := if v then ones lanes else 0

def column (p : Library) (s : Input) (i : Int) :=
  if i≤ -10 then fill (Wire.Beat.clock 0 i) ^^^ p (-i-10).toNat
  else fill (install 0 (packet s) (fun _ => s.val.testBit 3) i)

theorem fill_bit (v : Bool) (k : Key) : (fill v).testBit k.val=v := by
  have e : k.val<lanes := k.isLt
  cases v <;> simp [fill,ones_bit,e]

theorem column_bit (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (i : Int) (l : -(d:Int)-9≤i) :
    (column p s i).testBit k.val=board p d k s w i := by
  by_cases u : i≤ -10
  · let n := (-i-10).toNat
    have a : n<d := by unfold n;omega
    have e : i= -↑(beginTime 0+(n+1)) := by
      rw [show beginTime 0=9 from rfl]
      unfold n
      omega
    have t : tape p d k s w (n+1)=(p n).testBit k.val := by
      simp [tape,show n+1≤d by omega]
    rw [column,if_pos u,Nat.testBit_xor,fill_bit]
    change (Wire.Beat.clock 0 i ^^ (p n).testBit k.val)=_
    rw [board,e,Product.literal,t]
  rw [column,if_neg u,fill_bit,board]
  have e : Product.Same (fun _ => s.val.testBit 3) (tape p d k s w) 1 := by
    intro j g
    rw [show j=0 by omega,tape,if_pos rfl]
  apply Product.initial_prefix _ _ e
  rw [show beginTime 0=9 from rfl]
  omega

def pack (p : Library) (s : Input) (a : Int) : Nat → Nat
  | 0 => 0
  | n+1 => joinBit lanes (column p s a) (pack p s (a+1) n)

def Covers (x : Row) (k : Key) (a : Int) (n w : Nat) :=
  ∀ i : Nat,i<n → bit lanes w i k.val=x (a+↑i)

theorem prepared (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (a : Int) (l : -(d:Int)-9≤a) (n : Nat) :
    Covers (board p d k s w) k a n (pack p s a n) := by
  induction n generalizing a with
  | zero => intro i h;omega
  | succ n ih =>
    intro i h
    rw [pack]
    cases i with
    | zero =>
      rw [bit,Nat.mul_zero,Nat.zero_add,joinBit.here (show k.val<lanes from k.isLt),
        column_bit p d _ _ w _ l]
      simp
    | succ i =>
      rw [bit,joinBit.later,show a+↑(i+1:Nat)=a+1+↑i by omega]
      exact ih _ (by omega) _ (by omega)

theorem evolve {x : Row} {k : Key} {a : Int} {n w : Nat} (t : Nat)
    (h : Covers x k a (n+2*t) w) :
    Covers (run x t) k (a+↑t) n (sweep lanes w t) := by
  induction t generalizing x a w with
  | zero =>
    simpa [sweep,run] using h
  | succ t ih =>
    have r : Covers (step x) k (a+1) (n+2*t) (update lanes w) := by
      intro i g
      rw [update_bit,h i (by omega),h _ (by omega),h _ (by omega),step,
        show a+1+↑i-1=a+↑i by omega,show a+1+↑i=a+↑(i+1:Nat) by omega,
        show a+↑(i+1:Nat)+1=a+↑(i+2:Nat) by omega]
    rw [sweep,show a+↑(t+1:Nat)=a+1+↑t by omega,Nat.add_comm t 1,run_add]
    exact ih r

def result (p : Library) (s : Input) (d t n : Nat) :=
  sweep lanes (pack p s (-(d:Int)-9) (n+2*t)) t

theorem observed (p : Library) (d : Nat) (k : Key) (s : Input) (w : Digits)
    (t n : Nat) :
    Covers (run (board p d k s w) t) k (-(d:Int)-9+↑t) n (result p s d t n) :=
  evolve t (prepared p d k s w _ (Int.le_refl _) _)

end Rule30.Grid.Logic
