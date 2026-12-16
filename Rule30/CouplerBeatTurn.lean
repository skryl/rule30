import Rule30.CouplerBeatWire
import Rule30.BeatReachSeal

/-! Align east by 15 ticks per ten sites, then transmit back west by
25 ticks per ten sites. Each round trip costs exactly five samples. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def east (a : Int) (m : Nat) := a+10*(m:Int)

theorem shiftPair (x : Row) (a : Int) (n : Nat) (p : 0<t) :
    Pair (run x n) a t ↔ Pair x a (n+t) := by
  rw [Pair,Pair,and_iff_right p,and_iff_right (by omega : 0<n+t),
    ←run_add,←run_add,show n+(t-1)=n+t-1 by omega]

theorem shiftFirst (h : Ready x a) (g : Through x a (5*m)) (d : 0<t) :
    FirstPair (run x (15*m)) (a-1) t ↔ FirstPair x (a-1) (15*m+t) := by
  rw [FirstPair,FirstPair,shiftPair _ _ _ d]
  constructor
  · rintro ⟨p,l⟩
    refine ⟨p,?_⟩
    intro i e
    by_cases u : i≤15*m
    · exact protectedTime h g (by omega)
    have z := l (i-15*m) (by omega)
    rwa [shiftPair _ _ _ (by omega),Nat.add_sub_of_le (by omega)] at z
  rintro ⟨p,l⟩
  refine ⟨p,?_⟩
  intro i e u
  exact l (15*m+i) (by omega) ((shiftPair _ _ _ u.1).mp u)

theorem turn (h : Ready x a) (g : Through x a (5*m))
    (b : Ready (run x (15*m)) (east a m)) :
    FirstLow (run x (15*m)) (east a m) k ↔ FirstLow x a (5*m+k) := by
  have s : site (east a m) m=a := by unfold site east;omega
  have t : 15*m+(hit k m+8)=8*(5*m+k+1) := by unfold hit;omega
  constructor
  · intro u
    have d := distant b u m
    rw [s,shiftFirst h g (by omega),t] at d
    obtain ⟨j,r,e⟩ := (exactTime h).mp d
    rw [show 5*m+k=j by omega]
    exact r
  intro u
  have d := timed h u
  rw [←t,←shiftFirst h g (by omega)] at d
  have v : FirstPair (run x (15*m)) (site (east a m) m-1) (hit k m+8) := by
    rwa [s]
  obtain ⟨j,r,e⟩ := (firstDistant b).mp v
  rw [show k=j by unfold hit at e;omega]
  exact r

theorem residue (h : Ready x a) (g : Through x a (5*m+n))
    (b : Ready (run x (15*m)) (east a m)) : Through (run x (15*m)) (east a m) n := by
  intro i l d
  obtain ⟨j,p,r⟩ := earlier d
  have q : Through x a (5*m) := fun u e => g u (by omega)
  exact g (5*m+j) (by omega) ((turn h q b).mp r).1

theorem extension (h : Ready x a) (g : Through x a (5*m+(n+4))) :
    Ready (run x (15*m)) (east a m) ∧ Through (run x (15*m)) (east a m) (n+4) := by
  induction m generalizing n with
  | zero => simpa [run,east] using And.intro h g
  | succ m ih =>
    have e : Through x a (5*m+((n+5)+4)) := fun i l => g i (by omega)
    obtain ⟨u,v⟩ := ih e
    have b : Ready (run x (15*(m+1))) (east a (m+1)) := by
      rw [Nat.mul_succ,run_add,show east a (m+1)=east a m+10 by unfold east;omega]
      exact Reach.aligned u (fun i l => v i (by omega))
    exact ⟨b,residue h g b⟩

theorem lateTurn (h : Ready x a) (g : FirstLow x a k) (l : 5*m+4≤k) :
    Ready (run x (15*m)) (east a m) ∧ FirstLow (run x (15*m)) (east a m) (k-5*m) := by
  have d := (extension h (m:=m) (n:=0) (fun i p => g.2 i (by omega))).1
  refine ⟨d,(turn h (fun i p => g.2 i (by omega)) d).mpr ?_⟩
  rwa [Nat.add_sub_of_le (by omega)]

end Rule30.Coupler.Beat
