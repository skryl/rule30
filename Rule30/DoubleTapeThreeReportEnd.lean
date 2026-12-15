import Rule30.DoubleTapeThreeReportSignal
import Rule30.DoubleTapeThreeEndPeak

/-!
Finite command lists with a reporting boundary at the end. The
last key sends the marker east, preventing every later report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
open Ruler Routing.Op
set_option Elab.async false

def load (s : Cycle.Stream) (i : Nat) : Nat → Row
  | 0 => Finish.last
  | k+1 => (s i).make (load s (i+1) k)

def mount (s : Cycle.Stream) (q : State) (k : Nat) : Row :=
  fun j => if j< -2 then load s 0 k (j+2) else Three.select (seed 2) q j

variable {s p : Cycle.Stream} {r : Flags} {q : State} {x : Row} {m n i t k : Nat}

theorem mounted (s : Cycle.Stream) (q : State) (k : Nat) :
    Down (mount s q k) (load s 0 k) ∧ Mode (mount s q k) q := by
  refine ⟨?_,((seed_ready 2).select q).copy (fun _ _ => if_neg (by omega))⟩
  intro j hi
  rw [shift,mount,if_pos (by omega),show j+ -2+2=j by omega]

theorem match_prefix (s : Cycle.Stream) (i k : Nat) :
    Pins (load s i k) (Cycle.time s (i+k)-Cycle.time s i) (Cycle.tape s i) := by
  induction k generalizing i with
  | zero =>
    intro j lo hi
    rw [Nat.add_zero,Nat.sub_self] at lo
    omega
  | succ k ih =>
    have a := ih (i+1)
    have b := (s i).preserve a
    have e := Cycle.later s (i+1) k
    rw [Cycle.time,show i+1+k=i+(k+1) by omega] at e b
    intro j lo hi
    rw [load,Cycle.supply _ _ j hi]
    exact b j (by omega) hi

theorem same (s : Cycle.Stream) (q : State) (k : Nat) (j : Int)
    (lo : -2-↑(Cycle.time s k)≤j) :
    mount s q k j=Cycle.input s q j := by
  rw [mount,Cycle.input]
  split
  · exact match_prefix s 0 k (j+2) (by rw [Nat.zero_add,Cycle.time];omega) (by omega)
  rfl

theorem finish (d : Down x (load s i k)) (h : Mode x q) :
    Down (run x (Cycle.time s (i+k)-Cycle.time s i)) Finish.last ∧
    ∃ q, Mode (run x (Cycle.time s (i+k)-Cycle.time s i)) q := by
  induction k generalizing i x q with
  | zero =>
    rw [Nat.add_zero,Nat.sub_self,run]
    exact ⟨d,q,h⟩
  | succ k ih =>
    rw [load] at d
    obtain ⟨_,a,b⟩ := Op.send (o:=s i) d h
    have z := ih a b
    have e := Cycle.later s (i+1) k
    rw [Cycle.time,show i+1+k=i+(k+1) by omega] at e z
    rwa [show Cycle.time s (i+(k+1))-Cycle.time s i=
       (s i).period+(Cycle.time s (i+(k+1))-(Cycle.time s i+(s i).period)) by omega,run_add]

theorem terminal (s : Cycle.Stream) (q : State) (k : Nat) :
    Down (run (mount s q k) (Cycle.time s k)) Finish.last ∧
    ∃ a, Mode (run (mount s q k) (Cycle.time s k)) a := by
  obtain ⟨d,h⟩ := mounted s q k
  simpa only [Nat.zero_add,Cycle.time,Nat.sub_zero] using finish d h

def length (m n : Nat) := slots m*n+(3*m+2)
def date (m : Nat) (p : Cycle.Stream) (n : Nat) := clock m p n+404*(3*m+2)
def row (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) (n : Nat) :=
  mount (wrap m p r) q (length m n)

theorem guard_time (m : Nat) (p : Cycle.Stream) (r : Flags) (i j : Nat)
    (le : j≤3*m+4) :
    Cycle.time (wrap m p r) (slots m*i+j)=Cycle.time (wrap m p r) (slots m*i)+404*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (wrap m p r (slots m*i+j)).period=404 := by
      by_cases b : j≤3*m
      · rw [key _ _ _ _ _ b,Op.period]
      by_cases e : j=3*m+2
      · rw [e,pivot,Op.period]
      have k : j=3*m+1 ∨ j=3*m+3 := by omega
      rcases k with k|k
      · rw [k,flank _ _ _ _ _ (Or.inl rfl),Op.period]
      rw [k,flank _ _ _ _ _ (Or.inr rfl),Op.period]
    rw [←Nat.add_assoc,Cycle.time,ih (by omega),h,Nat.mul_succ,Nat.add_assoc]

theorem clock_time (m : Nat) (p : Cycle.Stream) (r : Flags) (i : Nat) :
    Cycle.time (wrap m p r) (slots m*i)=clock m p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,show slots m*i+slots m=slots m*i+(3*m+4)+1 by unfold slots;omega,
      Cycle.time,payload,guard_time _ _ _ _ _ (by omega),ih,clock,period,wait,Nat.add_assoc]

theorem date_time (m : Nat) (p : Cycle.Stream) (r : Flags) (n : Nat) :
    Cycle.time (wrap m p r) (length m n)=date m p n := by
  rw [length,guard_time _ _ _ _ _ (by omega),clock_time,date]

theorem low (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) (n : Nat) (j : Int)
    (lo : -2-↑(date m p n)≤j) : row m p r q n j=input m p r q j :=
  same _ _ _ j (by rwa [date_time])

theorem stop (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) (n : Nat) :
    Down (run (row m p r q n) (date m p n)) Finish.last ∧
    ∃ a, Mode (run (row m p r q n) (date m p n)) a := by
  rw [←date_time m p r n]
  exact terminal _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
