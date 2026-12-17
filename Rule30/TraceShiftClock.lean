import Rule30.TraceShiftBoundary

/-!
An exact copy across two interfaces with a restored cold start
forces not only spatial periodicity but a temporal period starting
at tick zero, for every ray up to the upper cut.
-/
namespace Rule30.TraceShift
open Ruler (frame)
open ClockAlarm (shift translate)

def Exact (x : Row) (a : Int) (d t : Nat) :=
  Returns x a d t 0 ∧ ∀ n, Match x a d t n

def Period (x : Row) (j : Int) (p : Nat) :=
  ∀ n (i : Int), i≤j → frame x n (i-p)=frame x n i

variable {x : Row} {a : Int} {d t p : Nat}

theorem trans (x : Row) (j : Int) (n : Nat) (i : Int) :
    frame (shift x j) n i=frame x n (i+j) := by
  rw [frame,frame,translate,show i+↑n+j=i+j+↑n by omega]

theorem Returns.shift (g : Returns x a d t p) (j : Int) (l : j≤0) :
    Returns (ClockAlarm.shift x j) a d t p := by
  intro i h
  rw [trans,trans,g _ (by omega),show i+j+↑d=i+↑d+j by omega]

theorem Exact.all (q : Exact x a d t) (n : Nat) : Returns x a d t n :=
  matched q.1 n (fun k _ => q.2 k)

theorem Exact.spatial (q : Exact x a d t) (h : 0<d) :
    ∃ r, 0<r ∧ r≤reach d t ∧ Period x (a+d) r := by
  obtain ⟨s,r,u,l,w⟩ := q.1.bound h
  rw [Ruler.origin] at w
  have f : Together x (shift x (-(r:Int))) := by
    refine ⟨a-s, ?_⟩
    intro i hi
    exact (w i hi).symm
  refine ⟨r,u,by omega,?_⟩
  intro n i li
  have z := f.all h q.all (fun k => (q.all k).shift _ (by omega)) n i li
  rw [trans] at z
  exact z.symm

theorem Exact.temporal (q : Exact x a d t) (l : Period x (a+d) p)
    (n : Nat) (i : Int) (h : i≤a+d) :
    frame x (n+p*t) i=frame x n i := by
  have e := extend (l (n+p*t)) i h d
  rw [Nat.mul_comm d p] at e
  exact e.symm.trans (follow i h p (fun _ _ => q.all _))

theorem Exact.station (q : Exact x a d t) (h : 0<d) (u : 0<t) :
    ∃ T, 0<T ∧ T≤reach d t*t ∧
      ∀ n (i : Int), i≤a+d → frame x (n+T) i=frame x n i := by
  obtain ⟨p,f,g,l⟩ := q.spatial h
  exact ⟨p*t,Nat.mul_pos f u,Nat.mul_le_mul_right t g,q.temporal l⟩

theorem Exact.dormant (q : Exact x a d t) (h : 0<d) {j : Int} (l : j+2≤a+d) :
    ∃ r, 0<r ∧ r≤reach d t ∧
      ∀ n, port (frame x (n+r*t)) j=port (frame x n) j := by
  obtain ⟨p,f,g,u⟩ := q.spatial h
  refine ⟨p,f,g,fun n => ?_⟩
  rw [port,port,q.temporal u _ _ (by omega),q.temporal u _ _ (by omega)]

end Rule30.TraceShift
