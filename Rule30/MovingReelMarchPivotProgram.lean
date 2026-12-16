import Rule30.MovingReelMarchPivotRound

/-!
Any sequence of insertions, waits and returns has one initial
western field for all four pairs. The pair present at the end of
one round supplies the next insertion without an external write.
-/
namespace Rule30.MovingReel.March.Pivot
open ForwardLoom.Braid (view view_run)
open Echo (route Agree Has)
open Cache (keep)
open Center.Reverse (word)

abbrev Plan := Nat → Op
def skip (p : Plan) (n : Nat) : Plan := fun i=>p (n+i)
def layer (p : Plan) : Nat → Row
  | 0 => fun _=>false
  | n+1 => install (p 0) (layer (skip p 1) n)

def rail (p : Plan) : Row := fun j=>layer p (-j).toNat j
def boot (p : Plan) (x y : Bool) : Row := fun j=>
  if j<0 then route [keep,keep] (rail p) j else Fifo.seed x y j

def elapsed (p : Plan) : Nat → Nat
  | 0 => 52
  | n+1 => elapsed p n+ticks (p n)

def shift (p : Plan) : Nat → Nat
  | 0 => 26
  | n+1 => shift p n+offset (p n)

def pair (p : Plan) (x y : Bool) : Nat → Bool × Bool
  | 0 => (x,y)
  | n+1 => out (p n).bit (pair p x y n).1 (pair p x y n).2

def frame (z : Row) (p : Plan) (n : Nat) := view (run z (elapsed p n)) (-(shift p n:Int))

variable {k t : Nat} (p : Plan)

theorem stable (h : k≤t) : Agree (layer p k) (layer p t) k := by
  induction k generalizing p t with
  | zero => intro j l g;omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t => rw [layer,layer];exact contracts (ih (skip p 1) (by omega)) (p 0)

theorem approximation (k : Nat) : Agree (rail p) (layer p k) k :=
  fun j l g=>stable p (show (-j).toNat≤k by omega) j (by omega) g

theorem fixed : Echo.West (rail p) (install (p 0) (rail (skip p 1))) := by
  intro j l
  let k := (-j).toNat
  have f := approximation p (k+1) j (by unfold k;omega) l
  rw [layer] at f
  exact f.trans (contracts (approximation (skip p 1) k) (p 0) j (by unfold k;omega) l).symm

variable (n : Nat) (x y : Bool)

theorem stepFrame (z : Row) : frame z p (n+1)=advance (frame z p n) (p n) := by
  funext j
  rw [frame,frame,advance,view_run,view,view,view,elapsed,shift,run_add]
  congr 1;omega

theorem readyAt {q : Row} (h : Echo.West q (rail (skip p n))) :
    Echo.West q (install (p n) (rail (skip p (n+1)))) := by
  have g := fixed (skip p n)
  rw [show skip (skip p n) 1=skip p (n+1) by funext j;simp [skip,Nat.add_assoc]] at g
  exact fun j l=>(h j l).trans (g j l)

theorem recurrence :
    Echo.West (frame (boot p x y) p n) (rail (skip p n)) ∧
    Has (frame (boot p x y) p n) (Duo.live (pair p x y n).1 (pair p x y n).2) := by
  induction n with
  | zero =>
    have w : Echo.West (boot p x y) (route [keep,keep] (rail p)) :=
      fun j l=>by rw [boot,if_pos l]
    have e : word (boot p x y) 0 24=Fifo.source x y := by
      rw [Center.words_equal (y:=Fifo.seed x y) (b:=0)
        (fun _ _=>by rw [boot,if_neg (by omega)])]
      exact Fifo.initial x y
    rw [show skip p 0=p by funext j;simp [skip]]
    exact Duo.start w e
  | succ n ih =>
    rw [stepFrame,pair]
    exact round (readyAt p n ih.1) ih.2

theorem every (h : k≤(p n).delay) :
    Triple.triple (hold (frame (boot p x y) p n) k)=
      sign (p n).bit (pair p x y n).1 (pair p x y n).2 := by
  have f := recurrence p n x y
  exact sites (waiting (readyAt p n f.1) f.2 h)

theorem header :
    issue (frame (boot p x y) p n) (p n) (-1)=
      (!(key (p n).bit (pair p x y n).1 (pair p x y n).2)) := by
  have f := recurrence p n x y
  have g := stored (readyAt p n f.1) f.2
  exact trigger g.1 g.2

def altered : Row :=
  let z:=issue (frame (boot p x y) p n) (p n)
  set z (!(z (-1)))

def changed := other (p n).bit (pair p x y n).1 (pair p x y n).2

theorem veto :
    Echo.West (station (altered p n x y) 5) (rail (skip p (n+1))) ∧
    Has (station (altered p n x y) 5) (Duo.live (changed p n x y).1 (changed p n x y).2) := by
  have f := recurrence p n x y
  have g := stored (readyAt p n f.1) f.2
  simp only [altered,header,Bool.not_not]
  exact diagnostic g.1 g.2

theorem independent (u v : Bool) (j : Int) (g : j≠12) (h : j≠11) :
    boot p x y j=boot p u v j := by simp only [boot,Fifo.seed,if_neg g,if_neg h]

theorem blank (j : Int) (h : 24≤j) : boot p x y j=false := by
  simp [boot,Fifo.seed,show ¬j<0 by omega,show ¬j<24 by omega,
    show j≠11 by omega,show j≠12 by omega]

end Rule30.MovingReel.March.Pivot
