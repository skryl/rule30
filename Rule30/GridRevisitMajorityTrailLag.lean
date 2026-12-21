import Rule30.Ruler

/-!
In moving coordinates a trit port records the near cell and its OR with the next cell. A fixed plate of w rays delays the first difference between two input streams by at least floor(w/2) ticks.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Window
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option Elab.async false

variable {x y : Row} {j : Int} {a b c d i k p r s t w : Nat}

def port (x : Row) (j : Int) (t : Nat) :=
  (frame x t j, frame x t j || frame x t (j+1))

def cell (x : Row) (j : Int) (t i : Nat) := frame x t (j-1-↑i)

def common (x y : Row) (j : Int) (w : Nat) :=
  ∀i<w,cell x j 0 i=cell y j 0 i

def quiet (x y : Row) (j : Int) (s : Nat) :=
  ∀t<s,port x j t=port y j t

def control (x : Row) (j : Int) (t : Nat) : Nat → Bool
  | 0 => (port x j t).2
  | 1 => cell x j t 0 || (port x j t).1
  | i+2 => cell x j t (i+1) || cell x j t i

theorem advance (x : Row) (j : Int) (t i : Nat) :
    cell x j (t+1) i=(cell x j t i ^^ control x j t i) := by
  have h (r : Int) :
      frame x (t+1) r=(frame x t r ^^ (frame x t (r+1) || frame x t (r+2))) := by
    rw [Ruler.add]
    generalize frame x t=y
    simp [frame,run,Rule30.step,localRule,show r+1+1=r+2 by omega]
  match i with
  | 0 =>
    rw [cell,h,control,port,cell,
      show (j-1-↑(0:Nat)+1)=j by omega,show (j-1-↑(0:Nat)+2)=j+1 by omega]
  | 1 =>
    rw [cell,h,control,cell,cell,port,show (j-1-↑(1:Nat)+1)=j-1-↑(0:Nat) by omega,
      show (j-1-↑(1:Nat)+2)=j by omega]
  | k+2 =>
    rw [cell,h,control,cell,cell,cell,
      show (j-1-↑(k+2:Nat)+1)=j-1-↑(k+1:Nat) by omega,
      show (j-1-↑(k+2:Nat)+2)=j-1-↑k by omega]

theorem local_control (h : port x j s=port y j t)
    (u : ∀r<i,cell x j s r=cell y j t r) :
    control x j s i=control y j t i := by
  match i with
  | 0 => rw [control,control,h]
  | 1 => rw [control,control,h,u _ (by decide)]
  | k+2 => rw [control,control,u _ (by omega),u _ (by omega)]

theorem cone (c : common x y j w) (u : quiet x y j s)
    (hw : i<w) (e : 2*(t-s)≤i) :
    cell x j t i=cell y j t i := by
  induction t generalizing i with
  | zero => exact c _ hw
  | succ t ih =>
    rw [advance,advance,ih hw (by omega)]
    by_cases l : t<s
    · exact congrArg (fun b => cell y j t i ^^ b)
        (local_control (u _ l) (fun k h => ih (by omega) (by omega)))
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm] at g
    subst i
    rw [control,control,ih (i:=k+1) (by omega) (by omega),ih (i:=k) (by omega) (by omega)]

theorem from_cells (e : 2≤w) (h : ∀i<w,w≤i+2 → cell x j s i=cell y j t i) :
    port x (j-↑w) s=port y (j-↑w) t := by
  have a:=h (w-1) (by omega) (by omega)
  have b:=h (w-2) (by omega) (by omega)
  unfold cell at a b
  rw [show (j-1-↑(w-1:Nat))=j-↑w by omega] at a
  rw [show (j-1-↑(w-2:Nat))=j-↑w+1 by omega] at b
  rw [port,port,a,b]

theorem lag (e : 2≤w) (c : common x y j w) (u : quiet x y j s)
    (d : port x (j-↑w) t≠port y (j-↑w) t) : s+w/2≤t := by
  by_cases h : s+w/2≤t
  · exact h
  exact (d (from_cells e (fun _ l r => cone c u l (by omega)))).elim

end Rule30.Grid.Revisit.Majority.Trail.Window
