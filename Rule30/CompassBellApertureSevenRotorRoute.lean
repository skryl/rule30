import Rule30.CompassBellApertureSevenRotorRead

/-!
Any number of complete undisturbed periods may elapse before the
first diagnostic. All copies use the same initial selector for a
given count target, independently of the list of interventions.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Octo (State)

def visit (i : State) (n : Nat) := Octo.delay i+280+70*n
def deadline (N k : Nat) := 149+70*N-84*k
def answer (N k m : Nat) (i : State) :=
  if k<m then Octo.arrival N i-84*m else deadline N k+41

def initial (N k : Nat) (g : Gate) (i : State) :=
  paste (delayRail (reader g) 0 (deadline N k)) (Octo.flight N i)

def left (N n : Nat) (cs : List Bool) := N-4-n-2*cs.length

variable {N n k : Nat}

theorem cross (i : State) (h : n+4≤N) :
    Crossing (Octo.flight N i) (visit i n) (N-4-n) := by
  have f := transit Octo.ready (Octo.valid i) n (N-4-n)
  rw [←Octo.shiftFlight,show 4+(n+(N-4-n))=N by omega,(Octo.times i).2] at f
  exact f

theorem openAt (i : State) (g : Gate) (h : n+4≤N) (v : visit i n≤deadline N k) :
    Gap (initial N k g i) (visit i n)
      (paste (delayRail (reader g) 0 (deadline N k-visit i n)) (run (Octo.flight N i) (visit i n))) := by
  have l : visit i n%7=0 := by have := (bounds i).2.2;unfold visit;omega
  have e := prelude (delayRail (reader g) 0 (deadline N k-visit i n)) (d:=0)
    Octo.ready (cross i h).quiet
  rw [←splitRail l,Nat.add_sub_of_le v] at e
  exact e

def Trial (s : Row) (t r : Nat) (cs : List Bool) (y : Bool) (due : Nat) :=
  (∀ j<t,¬alarm.fires (run s j)) ∧ Clear r cs (run s t) ∧
    Result (play r cs (run s t)) y (due-t-cost cs)

theorem schedule (i : State) (g : Gate) (cs : List Bool)
    (u : n+2*cs.length+2*k+7≤N) :
    Trial (initial N k g i) (visit i n) (left N n cs) cs
      (value i g k (count cs)) (answer N k (count cs) i) := by
  obtain ⟨a,b,_⟩ := bounds i
  obtain ⟨z,t⟩ := timing cs
  let d := deadline N k-visit i n-cost cs
  let r := left N n cs
  have w : visit i n+cost cs≤deadline N k := by unfold visit deadline;omega
  have p := openAt (n:=n) (N:=N) (k:=k) i g (by omega) (by omega)
  have q : Loaded (run (Octo.flight N i) (visit i n)) (r+2*cs.length) := by
    rw [show r+2*cs.length=N-4-n by unfold r left;omega]
    exact loaded (cross i (by omega))
  have e : cost cs+d=deadline N k-visit i n := by unfold d;omega
  obtain ⟨h,f,v⟩ := Loaded.execute cs q (reader g) d

  rw [e] at f v
  refine ⟨p.silent,?_⟩
  rw [p.eq,v]
  refine ⟨f,?_⟩
  have l : d+Octo.delay i+84*k=70*r+149+84*count cs := by
    unfold d r left;unfold deadline visit at *;omega
  have x : answer N k (count cs) i-visit i n-cost cs=wait r d k (count cs) := by
    unfold answer wait Octo.arrival
    split <;> unfold d r left at * <;> unfold visit at * <;> omega
  rw [x]
  exact h.result (by unfold r left;omega) i g k (count cs) l

theorem ordinary (i : State) (g : Gate) (u : 2*k+7≤N) :
    Result (initial N k g i) (value i g k 0) (answer N k 0 i) := by
  have w := schedule (N:=N) (k:=k) (n:=0) i g [] (by simp;omega)
  obtain ⟨q,_,e⟩ := w
  change Result (run (initial N k g i) (visit i 0)) (value i g k 0)
    (answer N k 0 i-visit i 0-0) at e
  have l : visit i 0≤answer N k 0 i := by
    have := (bounds i).2.1
    simp only [answer,Nat.not_lt_zero,if_false,deadline,visit];omega
  rw [Nat.sub_zero] at e
  have h : Gap (initial N k g i) (visit i 0)
      (run (initial N k g i) (visit i 0)) := ⟨rfl,q⟩
  rw [Result] at e ⊢
  split
  · rename_i z
    rw [if_pos z] at e
    simpa only [Nat.add_sub_of_le l] using h.completes e
  rename_i z;rw [if_neg z] at e
  exact fun v => e (h.eventual.mp v)

end Rule30.Watched.Control.Seven.Edge.Rotor
