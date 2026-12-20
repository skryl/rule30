import Rule30.BlankCodePast

/-!
Every step from an earlier layout consumes exactly two zeros
at the right end of its first nonblank tile. This bounds the
age of any row tiled with just one word and a blank.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

def fromEdge (x : Row) (b : Int) : Row := fun i => x (b+i)

theorem advance (v : Last m (fromEdge x (b+1)) d) (q : PairOff x (b+↑m)) :
    Last m (fromEdge (step x) b) (d+2) := by
  have l := v.lo
  have r := v.hi
  have e : x (b+1+d)=true := v.on
  have bound : d+2<↑m := by
    by_cases p : d+2=↑m
    · rw [show b+1+d=b+↑m-1 by omega,q.1] at e; contradiction
    by_cases p : d+1=↑m
    · rw [show b+1+d=b+↑m by omega,q.2] at e; contradiction
    omega
  have zero (i : Int) (a : b+1+d<i) (c : i≤b+↑m) : x i=false := by
    have z := v.off (i-(b+1)) (by omega) (by omega)
    rwa [fromEdge,show b+1+(i-(b+1))=i by omega] at z
  refine ⟨by omega,bound,?_,fun i a c => ?_⟩
  · rw [fromEdge,step,localRule,show b+(d+2)-1=b+1+d by omega,e,
      zero _ (by omega) (by omega),zero _ (by omega) (by omega)]
    rfl
  rw [fromEdge,step,localRule,zero _ (by omega) (by omega),
    zero _ (by omega) (by omega),zero _ (by omega) (by omega)]
  rfl

/-- The western tail is blank. The eastern end stays finite,
or it stays unbounded, throughout this part of the orbit. -/
def Steady (x : Row) := ∀t, Ends (run x (t+1)) → Ends (run x t)

theorem Ends.steady (f : Ends x) : Steady x := fun t _ => f.after t

theorem eventually (x : Row) : ∃t, Steady (run x t) := by
  by_cases done : ∃t, Ends (run x t)
  · obtain ⟨t,a⟩ := done
    exact ⟨t,a.steady⟩
  exact ⟨0,fun t u => False.elim (done ⟨t+1,u⟩)⟩

theorem spread (e : Edge x b) (z : Steady x) (p : 8≤m)
    (q : Layout m (run x t) (b-↑t) s) :
    ∃d : Int, 2*((t:Int)-8)≤d ∧ Last m (fromEdge (run x t) (b-↑t)) d := by
  induction t with
  | zero =>
    have used : Used m (fromEdge (run x 0) (b-↑(0:Nat))) :=
      ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (e.after _).1⟩
    obtain ⟨d,v⟩ := used.last
    exact ⟨d,by have := v.lo;omega,v⟩
  | succ t ih =>
    by_cases h : t+1≤8
    · have u : Used m (fromEdge (run x (t+1)) (b-↑(t+1))) :=
        ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (e.after _).1⟩
      obtain ⟨d,v⟩ := u.last
      exact ⟨d,by have := v.lo;omega,v⟩
    have mark := old_edge (t:=t+1) e (by omega)
    rw [run] at q mark
    obtain ⟨w,v⟩ := q.pull p mark (z t)
    rw [show b-↑(t+1)+1=b-↑t by omega] at w
    obtain ⟨d,g,a⟩ := ih w
    rw [show b-↑t=b-↑(t+1)+1 by omega] at a
    exact ⟨d+2,by omega,advance a v⟩

end Rule30.BlankCode
