import Rule30.TwoSixValvePipeWrite

/-!
At an output pulse the next three cells latch the signals
arriving now and on the next two ticks. This timing also leaves
room for the physical digit gate at the beginning of every request.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Log (Holds address)

structure Port where
  width : Nat
  phase : Tape
  now : Nat

/-- Semantic description of the line when all i latches are ready. -/
def station (s : Board) (i a : Nat) : Port :=
  ⟨i,fun j => if j<i then capture s a j else false,a+i⟩

/-- Append three new gates beginning at detection time t. -/
def add (s : Board) (u : Port) (t : Nat) : Port :=
  ⟨u.width+3,
    fun j => if j<u.width then u.phase j else
      if j<u.width+3 then input s (t+(j-u.width)) j else false,
    t+3⟩

/-- Operational transition. `now` labels the tick of readiness
in the proof and never enters the gate update. -/
def Move (s : Board) (u : Port) (delay d : Nat) (v : Port) :=
  ∃ n, First s u.phase u.width d (u.now+delay) n ∧
    v=add s u (u.now+delay+n)

variable {s : Board} {r : Tape} {u v z : Port} {o a i b j d k : Nat} {w : List Nat}

theorem First.unique (x : First s r i d b j) (y : First s r i d b k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|l|l
  · exact False.elim (Bool.noConfusion (x.1.symm.trans (y.2 _ l)))
  · exact l
  exact False.elim (Bool.noConfusion (y.1.symm.trans (x.2 _ l)))

theorem Move.unique (x : Move s u k d v) (y : Move s u k d z) : v=z := by
  obtain ⟨n,e,rfl⟩ := x
  obtain ⟨m,g,rfl⟩ := y
  rw [e.unique g]

theorem assemble (g : Locked s u.phase u.width a) :
    add s u (a+u.width)=station s (u.width+3) a := by
  unfold add station
  rw [Nat.add_assoc]
  congr 1
  funext j
  by_cases l : j<u.width
  · rw [if_pos l,if_pos (by omega),g _ l]
  rw [if_neg l,show a+u.width+(j-u.width)=a+j by omega]
  rfl

theorem capacity (l : 10≤i) : i+571≤2^i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have t := Nat.lt_two_pow_self (n:=m)
  rw [Nat.pow_add,show 2^10=1024 from rfl]
  omega

theorem start_ready (h : Calibrated s) (g : Holds (s.after a) o w)
    (p : 0<address o w.length) :
    Armed s (station s (address o w.length) a).phase o w a := by
  refine ⟨h,g,?_,p⟩
  intro j l
  simp only [station,if_pos l]

theorem detected (h : Calibrated s) (g : Holds (s.after a) o w)
    (p : 10≤address o w.length) (l : d<7) (slack : k≤571) :
    Move s (station s (address o w.length) a) k d
      (station s (address o (w++[d]).length) (arrival s o a d)) := by
  have t := start_ready h g (by omega)
  let i := address o w.length
  let b := a+i+k
  have y : b≤a+2^i := by have := capacity p;unfold b i;omega
  have r : b≤arrival s o a d := Nat.le_trans y (t.wait l)
  refine ⟨_,t.first l (by unfold b;omega : a≤b) y,?_⟩
  change _=add s _ (b+(arrival s o a d-b+i))
  rw [←Nat.add_assoc,Nat.add_sub_of_le r]
  have f := assemble (u:=station s i a) (t.locked d)
  rw [show address o (w++[d]).length=i+3 by
    simp only [i,address,List.length_append,List.length_singleton];omega]
  exact f.symm

end Rule30.Two.Six.Valve.Pipe
