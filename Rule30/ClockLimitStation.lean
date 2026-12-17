import Rule30.ClockLimitClose

/-!
The initial row for a comparison. The nominal arrival time is a
layout parameter independent of the generated score. Every detector
examines the same word at ordinary sites zero through sixteen.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave (Block Loaded state width offset duration)
open Ruler (frame)
open Quad.Glider.Courier (Below paste)
open ClockAlarm (shift translate)
open HiddenTile (Strip)

def Rings (x : Row) : Prop := ∃ t : Nat, Mark (run x t) 0

def insert (x : Row) (a : List Block) (n u : Nat) :=
  paste x (back (port a n) u) 0

def station (x : Row) (a : List Block) (n base : Nat) :=
  shift (insert x a n (date base n)) ↑(date base n)

variable {x : Row} {a : List Block} {n base d : Nat} {s : Bool}

theorem above (x : Row) (a : List Block) (n u : Nat) :
    ∀ i≥0, insert x a n u i=x i := by
  intro i hi;rw [insert,paste,if_neg (by omega)]

theorem below (x : Row) (a : List Block) (n u : Nat) :
    Below (insert x a n u) (back (port a n) u) 0 := by
  intro i hi;rw [insert,paste,if_pos hi]

theorem west (x : Row) (a : List Block) (n base : Nat) {i : Int}
    (lt : i< -6*↑(date base n)) :
    station x a n base i = decide (i%2=0) := by
  rw [station,shift,below _ _ _ _ _ (by omega),beyond _ _ _ (by omega),
    ClockSelector.checker,ClockSelector.odd]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem view (t : Nat) :
    Mark (run (station x a n base) t) 0 ↔
    Mark (run (insert x a n (date base n)) t) ↑(date base n) := by
  unfold station Mark Strip
  simp only [translate,Int.zero_add,
    show ∀i:Nat, (i:Int)+↑(date base n)=↑(date base n)+↑i by intro i;omega]

theorem agrees (x : Row) (a : List Block) (n u t : Nat) (ht : t≤u) :
    Mark (run (insert x a n u) t) ↑u ↔ Mark (run x t) ↑u := by
  have eq (i : Nat) : run (insert x a n u) t (↑u+↑i) = run x t (↑u+↑i) := by
    have f := Ruler.same (above x a n u) t (↑u+↑i-↑t) (by omega)
    rw [frame,frame,Int.sub_add_cancel] at f
    exact f
  unfold Mark Strip
  simp only [eq]

theorem accepts (h : Loaded x (start a n) (a++train n)) (v : x (start a n+957)=s)
    (on : state a s=false) (hd : d≤n) (whenAt : duration a s+306*d=base) :
    Mark (run (station x a n base) (date base n-1401*d)) 0 := by
  obtain ⟨b,c⟩ := early h v on hd whenAt
  exact (view _).mpr ((agrees _ _ _ _ _ b).mpr c)

theorem rejects (h : Loaded x (start a n) (a++train n)) (v : x (start a n+957)=s)
    (on : state a s=false) (cap : date base n+17≤1401*n)
    (lateBy : base+1111 ≤ duration a s)
    (aligned : (port a n+date base n)%34=2) : ¬Rings (station x a n base) := by
  rintro ⟨t,f⟩
  rw [view] at f
  by_cases lt : t≤date base n
  · exact late h v on cap lateBy lt ((agrees _ _ _ _ _ lt).mp f)
  let u := date base n
  have lock := fasten (below x a n u) (by
    intro k hk i hi
    rw [Ruler.same (above x a n u) k _ (by omega)]
    exact waiting h v on (by omega) k hk i hi) aligned
  rw [show t=u+(t-u) by unfold u;omega,run_add] at f
  exact shut lock _ f

end Rule30.ClockLimit
