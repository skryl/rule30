import Rule30.CopperEqualBase

/-! The quiet reference at unit stride and its triple stride
share the same address after one physical tick. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

private theorem transferred {x y : Row} {a : Int} {t : Nat}
    (h : Rightmost (frame x t) x a) (e : ∀ i>a, y i=x i) :
    Rightmost (frame y t) y a := by
  constructor
  · by_cases l : y a=x a
    · have s : ∀ i≥a, y i=x i := by
        intro i g
        by_cases p : i=a
        · rw [p];exact l
        exact e _ (by omega)
      rw [Ruler.same s _ _ (by omega),l]
      exact h.1
    have u := (Ruler.front (show Rightmost y x a from ⟨l,e⟩) t).1
    exact (show ∀ i j k m : Bool,i≠j → j≠k → m≠k → i≠m by decide) _ _ _ _ u h.1 l
  intro i l
  rw [Ruler.same (a:=a+1) (fun j hj => e j (by omega)) _ _ (by omega),h.2 _ l,e _ l]

private theorem shifted {x y : Row} {a : Int} {t : Nat}
    (h : Rightmost (frame x t) x a) (e : ∀ i>a+1, y i=run x 1 i) :
    Rightmost (frame y t) y (a+1) := by
  have f : run (frame x t) 1=frame (run x 1) t := by
    funext i
    have z := congrFun (Ruler.add x t 1) (i-↑(1:Nat))
    rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
      show i-↑(1:Nat)+(↑t+↑(1:Nat))=i+↑t by omega,Nat.add_comm t 1,run_add] at z
    exact z.symm
  have g := h.after 1
  rw [f,Int.natCast_one] at g
  exact transferred g e

variable (q : Setup) (b : Bool)

theorem rayed {x : Row} (a : ∀i>pin q,x i=run (Loop.start q true) 1 i) :
    Rightmost (frame x (2^rank q.k)) x (pin q) := by
  have h := (Loop.clock q true 0).change (rank q.k)
  rw [Loop.tap,Clock.row,show (Loop.clock q true 0).P=1 from rfl,Nat.one_mul] at h
  exact shifted h a

theorem returns {x : Row} (a : ∀i>pin q,x i=run (Loop.start q true) 1 i) :
    Returns x (pin q+1-↑(300:Nat)) (Loop.span q) := by
  have h : Returns x (pin q+1) (2^rank q.k) := fun i l => (rayed q a).2 _ (by omega)
  intro i l
  exact ((h.deep 300).repeatAt q.w 0 i l).trans (congrFun (Ruler.origin _) i)

theorem idle : start q true=standby q := by
  have x := returns q (upper q) (pin q) (by omega)
  rw [frame,position,Int.sub_add_cancel,restored,high] at x
  funext i
  rw [start]
  split
  · subst i
    rw [position]
    exact x
  rfl

theorem change3 : Rightmost (frame (start q b) (3*2^rank q.k)) (start q b) (pin q) := by
  have h := Loop.tripleChange q true 0 (rank q.k)
  rw [Loop.tap] at h
  exact shifted h (ahead q b)

private theorem dyadic (j : Nat) : 3*2^j%13≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

def clock (e : Nat) : Clock where
  x := start q b
  d := roof q
  P := 3
  E := e
  B j := Copper.locate (start q b) (roof q) (west q) (3*2^j)
  H i l := by
    have ret : Returns (start q b) (roof q) 1 := by
      intro r h
      rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,
        support q b (r+1) (by omega),support q b (r+1+1) (by omega)]
      simp [localRule]
    exact (ret.repeatAt 3 0 i l).trans (congrFun (Ruler.origin _) i)
  L j := Copper.found (left q b) (by rw [topPosition];unfold west;omega) (dyadic _)

theorem tap (e : Nat) : (clock q b e).tap (rank q.k)=pin q :=
  ((clock q b e).change (rank q.k)).unique (change3 q b)

end Rule30.Copper.Equal
