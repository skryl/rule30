import Rule30.DoubleRelayBobbinTrackQuietSpareContact
import Rule30.CompassBellApertureSevenShoreWave

/-! Independent front positions and a single unclocked two-tick
receiver at site zero. The first falling edge separates the equal,
left-first, and right-first regimes, with one equality exception. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
open Watched.Control.Seven.Edge.Shore (stripe Fixed Gap)
set_option Elab.async false

def Across (x : Row) (n m : Nat) := Gap x (-2*↑n) (2*↑m)
def fall (x : Row) (s : Nat) := run x s 0=true ∧ run x (s+1) 0=false
def seen (x : Row) := ∃s,fall x s

variable {x : Row} {n m : Nat}

theorem Across.clear (h : Across x n m) (s : Nat) (a : s<2*n) (b : s<2*m) :
    run x s 0=false := by
  have f (t : Nat) (i : Int) (l : -2*↑n+↑t<i) (r : i<2*↑m-↑t) :
      run x t i=false := by
    induction t generalizing i with
    | zero => exact h.empty _ (by omega) (by omega)
    | succ t ih =>
      rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]
      rfl
  exact f _ _ (by omega) (by omega)

theorem Across.advance (h : Across x n m) (ne : n≠m) (k : Nat) (a : k≤n) (b : k≤m) :
    Gap (run x (2*k)) (-2*↑n+2*↑k) (2*↑m-2*↑k) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have d := (ih (by omega) (by omega)).cross (by omega)
    rw [←run_add] at d
    rw [Nat.mul_succ,show -2*↑n+2*↑(k+1:Nat)= -2*↑n+2*↑k+2 by omega,
      show (2:Int)*↑m-2*↑(k+1:Nat)=2*↑m-2*↑k-2 by omega]
    exact d

theorem Across.quiet (h : Across x n m) (l : n<m ∨ n=m+1) :
    ∀s,run x s 0=decide (2*min n m≤s) := by
  have f : Fixed (run x (2*min n m)) 0 := by
    rcases l with l|rfl
    · rw [Nat.min_eq_left (by omega)]
      have g := h.advance (by omega) n (by omega) (by omega)
      rw [show -2*↑n+2*↑n=(0:Int) by omega] at g
      exact g.left
    rw [Nat.min_eq_right (by omega)]
    have g := h.advance (by omega) m (by omega) (by omega)
    rw [show -2*↑(m+1:Nat)+2*↑m=(-2:Int) by omega,Int.sub_self] at g
    intro i u
    rcases (show i≤ -2 ∨ i= -1 ∨ i=0 by omega) with z|rfl|rfl
    · exact g.left _ z
    · exact g.empty _ (by decide) (by decide)
    exact g.right
  intro s
  by_cases d : 2*min n m≤s
  · rw [decide_eq_true d,←Nat.add_sub_of_le d,run_add]
    exact f.forever (by decide) _ _ (by decide)
  rw [decide_eq_false d]
  exact h.clear _ (by omega) (by omega)

theorem Across.early (h : Across x n m) (l : m+2≤n) :
    run x (2*m) 0=true ∧ fall x (2*m+1) := by
  have a := h.advance (by omega) m (by omega) (by omega)
  rw [Int.sub_self] at a
  have u : run x (2*m+1) 0=true := by
    rw [run,Rule30.step,a.empty _ (by omega) (by omega),a.right]
    rfl
  have v : run x (2*m+1) (-1)=true := by
    rw [run,Rule30.step,a.empty _ (by omega) (by omega),a.empty _ (by omega) (by omega),
      show (-1:Int)+1=0 by decide,a.right]
    rfl
  refine ⟨a.right,u,?_⟩
  rw [run,Rule30.step,u,show (0:Int)-1= -1 by decide,v]
  rfl

theorem Across.equal (h : Across x m m) (g : 0<m) :
    run x (2*m) 0=false ∧ fall x (2*m+1) := by
  cases m with
  | zero => omega
  | succ m =>
    let a : Int := -2*↑(m+1:Nat)-2
    have z : Ready x a m true := by
      have r : a+↑(distance m)=2*↑(m+1:Nat) := by unfold a distance;omega
      constructor
      · rw [h.left _ (by unfold a;omega),stripe,decide_eq_true (by unfold a;omega)]
      · rw [h.left _ (by unfold a;omega),stripe,decide_eq_false (by unfold a;omega)]
      · rw [h.left _ (by unfold a;omega),stripe,decide_eq_true (by unfold a;omega)]
      · intro i l u
        exact h.empty _ (by unfold a at l;omega) (by omega)
      rw [r]
      exact h.right
    have l := z.meet.2.2.1
    have u := z.last.2.1
    have v := z.read
    rw [atRay,show a+↑(2*m+2:Nat)+2=0 by unfold a;omega] at l
    rw [atRay,show a+↑(2*m+3:Nat)+1=0 by unfold a;omega] at u
    rw [atRay,duration,show a+↑(2*m+4:Nat)+0=0 by unfold a;omega] at v
    rw [Nat.mul_succ]
    exact ⟨l,u,v⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
