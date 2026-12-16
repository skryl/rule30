import Rule30.QueueVetoGeneratedBoard

/-! The tap need not be searched for again on the two input
rows. Its address comes from a reference with no payload. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

private theorem transfer {x y : Row} {a : Int} {t : Nat}
    (h : Rightmost (frame x t) x a) (e : ∀ i>a, y i=x i) :
    Rightmost (frame y t) y a := by
  constructor
  · by_cases l : y a=x a
    · have s : ∀ i≥a, y i=x i := by
        intro i g
        by_cases q : i=a
        · rw [q];exact l
        exact e _ (by omega)
      rw [Ruler.same s _ _ (by omega),l]
      exact h.1
    have u := (Ruler.front (show Rightmost y x a from ⟨l,e⟩) t).1
    exact (show ∀ i j k m : Bool,i≠j → j≠k → m≠k → i≠m by decide) _ _ _ _ u h.1 l
  intro i l
  rw [Ruler.same (a:=a+1) (fun j hj => e j (by omega)) _ _ (by omega),h.2 _ l,e _ l]

private theorem ahead {x : Row} (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

theorem top : start k b (roof k)=true := by
  have u := atEntry k b 0 (by have := strict k;rw [position];unfold roof at this;omega)
  have l : anchor 0=true := (lower _ _ _).current
  have r : ∀ n : Nat, ∀ i>roof k+↑n,run (start k b) n i=false := by
    intro n
    induction n with
    | zero => simpa [run] using support k b
    | succ n ih =>
      intro i hi
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  have j : ∀ n : Nat,run (start k b) n (roof k+↑n)=start k b (roof k) := by
    intro n
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,step,show roof k+↑(n+1:Nat)-1=roof k+↑n by omega,ih,
        r n _ (by omega),r n _ (by omega)]
      simp [localRule]
  have a := j (entry k)
  rw [show roof k+↑(entry k)=0 by unfold roof;omega,u,l] at a
  exact a.symm

def clock (e : Nat) : Clock where
  x := start k b
  P := 1
  E := e
  d := roof k
  B j := Copper.locate (start k b) (roof k) (west k) (2^j)
  H i l := by
    rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,
      support k b (i+1) (by omega),support k b (i+1+1) (by omega)]
    simp [localRule]
  L j := by
    have a := enough k
    have u := summit k
    rw [Nat.one_mul]
    exact Copper.found (left k b) (by unfold west;omega) (nonzero j)

theorem tap (e : Nat) : (clock k b e).tap (rank k)=ray k := by
  have c : Rightmost (frame anchor (2^rank k)) anchor (ref.tap (rank k)) := by
    have c := ref.change (rank k)
    rw [Clock.row,show ref.P=1 from rfl,Nat.one_mul] at c
    exact c
  have d := transfer c (atEntry k b)
  have f := ((clock k b e).change (rank k)).after (entry k)
  rw [Clock.row,show (clock k b e).P=1 from rfl,Nat.one_mul,ahead] at f
  have a := f.unique d
  rw [position] at a
  omega

theorem returns : Returns (start k b) (ray k+1-↑(300:Nat)) (span k) := by
  have u := ((clock k b 0).change (rank k)).2
  rw [tap,Clock.row,show (clock k b 0).P=1 from rfl,Nat.one_mul] at u
  have v : Returns (start k b) (ray k+1) (2^rank k) := fun i l => u i (by omega)
  exact v.deep 300

end Rule30.QueueVeto.Generated
