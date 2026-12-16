import Rule30.TrackClockRepeat
import Rule30.Front
import Rule30.Center

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

/-! Input identity on finite Rule 30 rows, even after independent
changes of origin in both time and space. A seed with first two
bits 10 cannot be a later generation of a finite active seed. -/

def Root (x : Row) :=
  Center.Edge x 0 ∧ x 1=false ∧ ∃ b,∀ i>b,x i=false

def Match (x y : Row) (d : Int) := ∀i,x i=y (i+d)

variable {x y : Row}

theorem Match.flip (m : Match x y d) : Match y x (-d) := by
  intro i
  rw [m,show i+-d+d=i by omega]

theorem shifted (x : Row) (d : Int) (k : Nat) :
    run (fun i => x (i+d)) k = fun i=>run x k (i+d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,ih]
    funext i
    simp only [run,step,show i-1+d=i+d-1 by omega,show i+1+d=i+d+1 by omega]

theorem endsAt {b : Int} (h : ∀i>b,x i=false) (k : Nat) :
    ∀ i>b+k, run x k i=false := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    intro i u
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem cancel (a : Root x) (b : Root y)
    (m : Match (run x (s+t)) (run y t) d) : Match (run x s) y d := by
  obtain ⟨i,h⟩ := a.2.2
  obtain ⟨j,g⟩ := b.2.2
  suffices u : run x s=(fun l=>y (l+d)) from fun l=>congrFun u l
  apply Classical.byContradiction
  intro z
  apply run_ne_of_bounded (r:=max (i+s) (j-d)) z _ t
  · rw [←run_add,shifted]
    exact funext m
  intro l q
  exact (endsAt h s _ (by omega)).trans (g _ (by omega)).symm

theorem second (a : Root x) (k : Nat) :
    run x (k+1) (0-↑k)=true := by
  have e := a.1.after k
  rw [run,step,e.1,e.2 _ (by omega)]
  rfl

theorem first (a : Root x) (b : Root y) (m : Match (run x s) y d) :
    s=0 ∧ d=0 ∧ x=y := by
  have z := a.1.after s
  have h : 0-(s:Int)+d=0 := by
    by_cases l : 0-(s:Int)+d<0
    · have f := z.1
      rw [m,b.1.2 _ l] at f
      contradiction
    by_cases l : -d<0-(s:Int)
    · have f := z.2 _ l
      rw [m,show -d+d=0 by omega,b.1.1] at f
      contradiction
    omega
  cases s with
  | zero =>
    obtain rfl : d=0 := by omega
    exact ⟨rfl,rfl,funext (fun i=>by simpa [run] using m i)⟩
  | succ k =>
    have f := second a k
    rw [m,show 0-↑k+d=1 by omega,b.2.1] at f
    contradiction

theorem separate (a : Root x) (b : Root y)
    (m : Match (run x s) (run y t) d) : s=t ∧ d=0 ∧ x=y := by
  rcases Nat.le_total s t with l|l
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le l
    rw [h,Nat.add_comm s] at m
    obtain ⟨e,f,g⟩ := first b a (cancel b a m.flip)
    exact ⟨by omega,by omega,g.symm⟩
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le l
  rw [h,Nat.add_comm t] at m
  obtain ⟨e,f,g⟩ := first a b (cancel a b m)
  exact ⟨by omega,f,g⟩

theorem frames (a : Root x) (b : Root y)
    (m : Match (frame x s) (frame y t) d) : s=t ∧ d=0 ∧ x=y := by
  have r : Match (run x s) (run y t) (d+t-s) := by
    intro i
    have e := m (i-s)
    unfold frame at e
    rwa [show i-↑s+↑s=i by omega,show i-↑s+d+↑t=i+(d+↑t-↑s) by omega] at e
  obtain ⟨e,f,g⟩ := separate a b r
  exact ⟨e,by omega,g⟩

end Rule30.TrackOrigin
