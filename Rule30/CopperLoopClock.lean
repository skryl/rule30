import Rule30.CopperLoopStart

/-! The same dyadic address works at both unit stride and stride three.
A translated version of the quiet reference supplies the address. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

variable (q : Setup) (b : Bool)

def clock (e : Nat) : Clock where
  x := start q b
  d := roof q
  P := 1
  E := e
  B j := Copper.locate (start q b) (roof q) (west q) (2^j)
  H i l := by
    rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,
      support q b (i+1) (by omega),support q b (i+1+1) (by omega)]
    simp [localRule]
  L j := by
    rw [Nat.one_mul]
    exact Copper.found (left q b) (by unfold west roof;omega) (nonzero j)

private theorem transfer {x y : Row} {a : Int} {t : Nat}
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

private theorem ahead {x : Row} (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

theorem anchorTap : Rightmost (frame (medium q) (2^rank q.k)) (medium q) (pos q) := by
  have c : Rightmost (frame anchor (2^rank q.k)) anchor (ref.tap (rank q.k)) := by
    have c := ref.change (rank q.k)
    rw [Clock.row,show ref.P=1 from rfl,Nat.one_mul] at c
    exact c
  constructor
  · rw [medium,move,translated,pos,Int.sub_add_cancel]
    exact c.1
  intro i l
  rw [medium,move,translated]
  exact c.2 _ (by unfold pos at l;omega)

theorem tap (e : Nat) : (clock q b e).tap (rank q.k)=ray q := by
  have d := transfer (anchorTap q) (exposed q b)
  have f := ((clock q b e).change (rank q.k)).after (entry q)
  rw [Clock.row,show (clock q b e).P=1 from rfl,Nat.one_mul,ahead] at f
  have a := f.unique d
  rw [position] at a
  omega

theorem returns : Returns (start q b) (ray q+1-↑(300:Nat)) (span q) := by
  have u := ((clock q b 0).change (rank q.k)).2
  rw [tap,Clock.row,show (clock q b 0).P=1 from rfl,Nat.one_mul] at u
  have v : Returns (start q b) (ray q+1) (2^rank q.k) := fun i l => u i (by omega)
  intro i l
  exact ((v.deep 300).repeatAt q.w 0 i l).trans (congrFun (Ruler.origin _) i)

private theorem triple (x : Row) (t : Nat) (a : Int)
    (h : Rightmost (frame x t) x a) : Rightmost (frame x (3*t)) x a := by
  have ret : Returns x (a+1) t := fun i l => h.2 i (by omega)
  have v : Returns x a (t+t) := by
    have w := ret.twice
    rw [Int.add_sub_cancel] at w
    exact w
  have u (i : Int) (l : a≤i) : frame x (3*t) i=frame x t i := by
    rw [show 3*t=t+t+t by omega,Ruler.add]
    exact Ruler.same v _ _ l
  exact ⟨by rw [u _ (by omega)];exact h.1,fun i l => (u _ (by omega)).trans (h.2 _ l)⟩

theorem tripleChange (e j : Nat) :
    Rightmost (frame (start q b) (3*2^j)) (start q b) ((clock q b e).tap j) := by
  apply triple
  have c := (clock q b e).change j
  rw [Clock.row,show (clock q b e).P=1 from rfl,Nat.one_mul] at c
  exact c

def clock3 (e : Nat) : Clock where
  x := start q b
  d := roof q
  P := 3
  E := e
  B j := (clock q b e).distance j
  H i l := by
    have a := (clock q b e).fixed 3 i l
    rw [Clock.row,show (clock q b e).P=1 from rfl,Nat.one_mul] at a
    exact a
  L j := (tripleChange q b e j).1

theorem tap3 (e : Nat) : (clock3 q b e).tap (rank q.k)=ray q :=
  ((clock3 q b e).change (rank q.k)).unique (tripleChange q b e _)
    |>.trans (tap q b e)

end Rule30.Copper.Loop
