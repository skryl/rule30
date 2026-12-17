import Rule30.TraceShiftClock

/-!
Compare two cuts in the same row after the advancing disturbance
has reached each cut. Even after the initial quiet ticks have been
discarded, their complete port histories cannot be identical when
the background phases match.
-/
namespace Rule30.TraceShift
open Ruler (frame)

def Aligned (y : Row) (d t : Nat) :=
  ∀ n i, frame y (n+t) i=frame y n (i+d)

def Quiet (x y : Row) (j : Int) (T : Nat) :=
  ∀ n<T, ∀ i≤j+2, frame x n i=frame y n i

def Wake (x : Row) (j : Int) (T : Nat) :=
  fun n : Nat => port (frame x (T+n)) j

def Disturbed (x y : Row) (j : Int) :=
  ∃ n, ∃ i≤j, frame x n i≠frame y n i

variable {x y : Row} {d t T : Nat} {a : Int}

theorem Aligned.exact (h : Aligned y d t) (a : Int) : Exact y a d t := by
  refine ⟨fun i _ => h 0 i,?_⟩
  intro n
  rw [Match,port,port,h,h,show a+1+↑d=a+↑d+1 by omega,show a+2+↑d=a+↑d+2 by omega]

theorem Quiet.same (g : Quiet x y a T) (n : Nat) (h : n<T) :
    port (frame x n) a=port (frame y n) a := by
  rw [port,port,g n h _ (by omega),g n h _ (by omega)]

theorem start (h : Aligned y d t) (p : 0<T)
    (g : Quiet x y (a+d) T) (f : Quiet x y a (T+t)) :
    Returns x a d t 0 := by
  intro i l
  rw [f _ (by omega) _ (by omega),g _ (by omega) _ (by omega),h]

theorem before (h : Aligned y d t) (g : Quiet x y (a+d) T)
    (f : Quiet x y a (T+t)) (n : Nat) (l : n<T) : Match x a d t n := by
  unfold Match
  rw [f.same _ (by omega),g.same n l]
  exact (h.exact a).2 n

theorem separate (h : Aligned y d t) (u : 0<d) (p : 0<T)
    (g : Quiet x y (a+d) T) (f : Quiet x y a (T+t))
    {n : Nat} {i : Int} (l : i≤a+d) (v : frame x n i≠frame y n i) :
    ∃ k, T+k<horizon d t n ∧ Wake x a (T+t) k≠Wake x (a+d) T k := by
  have w : Together x y := by
    refine ⟨a,?_⟩
    intro j hj
    simpa only [Ruler.origin] using g 0 p j (by omega)
  obtain ⟨k,b,e⟩ := clash w u (start h p g f) (h.exact a).1 l v
  have r := e.resolve_right (fun z => z ((h.exact a).2 k))
  have q : T≤k := Nat.le_of_not_lt fun w => r (before h g f k w)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
  refine ⟨m,b,?_⟩
  rw [Wake,Wake,show T+t+m=T+m+t by omega]
  exact r

theorem distinct (h : Aligned y d t) (u : 0<d) (p : 0<T)
    (g : Quiet x y (a+d) T) (f : Quiet x y a (T+t))
    (v : Disturbed x y (a+d)) : Wake x a (T+t)≠Wake x (a+d) T := by
  obtain ⟨_,_,l,w⟩ := v
  obtain ⟨k,_,r⟩ := separate h u p g f l w
  exact fun e => r (congrFun e k)

end Rule30.TraceShift
