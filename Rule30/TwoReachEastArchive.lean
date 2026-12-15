import Rule30.TwoReachEastZero
import Rule30.Front

/-!
An autonomous serial execution leaves an unbounded record of its
commands in the east wake. At the end of n slots, n moving sites
56, 113, ..., 57*n-1 determine all n commands. The same record can
be read after any additional raw ticks, with a shift of one cell
east per tick. The reader needs the initial east side, but nothing
from the initial western command tape or the continuation.
-/
namespace Rule30.Two.Reach.East.Archive
open Recurrent (frame translate)
open Feedback.Five

def Match (x z : Row) := ∀ i : Int, 0≤i → x i=z i
def erased (z : Row) : Row := fun i => if i<0 then false else z i
def send (z : Row) (b : Bool) : Row :=
  frame (fun i => if i<0 then slot b Dwell.profile i else z i) 3

/-- Information at the leftmost point of a light cone is never lost. -/
theorem boundary {x y : Row} {i : Int} (e : ∀ j : Int, i<j → x j=y j) (k : Nat) :
    run x k (i+k)=run y k (i+k) ↔ x i=y i := by
  constructor
  · intro h
    by_cases f : x i=y i
    · exact f
    exact False.elim ((Rightmost.after (x:=x) (y:=y) (j:=i) ⟨f,e⟩ k).1 h)
  intro h
  apply light_cone
  intro j lo _
  by_cases f : i=j
  · exact f ▸ h
  exact e j (by omega)

variable {x z tail : Row} {b : Bool} {s : State} {w : List Bool}

theorem next (e : Match x z) (g : Live x (b::w) tail s) :
    Match (frame x 3) (send z b) := by
  intro i l
  unfold send frame
  apply light_cone
  intro j lo _
  split
  next h =>
    exact (g.base j h).trans (Dwell.fixed [b] (load w tail) Dwell.profile j
      (by simp;omega) h)
  next h => exact e j (by omega)

def bit (z y : Row) (t : Nat) : Bool :=
  y (-1+t) ^^ run (erased z) t (-1+t)

theorem head (e : Match x z) (t : Nat) : bit z (run x t) t=x (-1) := by
  have a := boundary (x:=x) (y:=erased z) (i:=-1)
    (fun j h => by rw [erased,if_neg (by omega)];exact e _ (by omega)) t
  rw [show erased z (-1)=false by rfl] at a
  unfold bit
  exact (show ∀ p q r : Bool, (p=q ↔ r=false) → (p ^^ q)=r by decide) _ _ _ a

/-- The east argument z contains the known input data from site zero
onward. Only a single site of the observation y is used per command. -/
def read (z y : Row) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let b := bit z y (39*(n+1)+t)
    b :: read (send z b) (fun i => y (i-18)) t n

theorem read_length (z y : Row) (t n : Nat) : (read z y t n).length=n := by
  induction n generalizing z y with
  | zero => rfl
  | succ n ih => rw [read,List.length_cons,ih]

theorem restore (e : Match x z) (g : Live x w tail s) (t : Nat) :
    read z (run x (39*w.length+t)) t w.length=w := by
  induction w generalizing z x s with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,read,head e,g.command]
    have h := ih (next e g) g.next
    unfold frame at h
    have eq : run (fun i => run x (13*3) (i-6*↑(3:Nat))) (39*w.length+t)=
        (fun i => run x (39*(w.length+1)+t) (i-18)) := by
      funext i
      rw [translate,← run_add,show 13*3+(39*w.length+t)=39*(w.length+1)+t by omega]
      rfl
    rw [eq] at h
    exact congrArg (b :: ·) h

def site (n t j : Nat) : Int := 39*n+(t:Int)-1-57*j

/-- The decoder is a bijection on the indicated n read sites, for
any fixed initial east profile and any fixed elapsed time. -/
theorem same (z x y : Row) (t n : Nat) :
    read z x t n=read z y t n ↔ ∀ j : Nat, j<n → x (site n t j)=y (site n t j) := by
  induction n generalizing z x y with
  | zero => simp [read]
  | succ n ih =>
    have top : bit z x (39*(n+1)+t)=bit z y (39*(n+1)+t) ↔
        x (site (n+1) t 0)=y (site (n+1) t 0) := by
      unfold bit site
      rw [Bool.xor_left_inj,show -1+↑(39*(n+1)+t:Nat)=39*↑(n+1:Nat)+(t:Int)-1-57*↑(0:Nat)
        by omega]
    have step (j : Nat) : site n t j-18=site (n+1) t (j+1) := by unfold site;omega
    rw [read,read,List.cons.injEq]
    constructor
    · rintro ⟨a,c⟩ j l
      cases j with
      | zero => exact top.mp a
      | succ j =>
        rw [a] at c
        have v := (ih _ _ _).mp c j (by omega)
        rwa [step] at v
    intro h
    have a := top.mpr (h 0 (by omega))
    refine ⟨a,?_⟩
    rw [a]
    apply (ih _ _ _).mpr
    intro j l
    dsimp only
    rw [step]
    exact h _ (by omega)

theorem program (z y : Row) (t n : Nat)
    (e : Match x z) (g : Live x (read z y t n) tail s) :
    ∀ j : Nat, j<n → run x (39*n+t) (site n t j)=y (site n t j) := by
  apply (same z _ _ t n).mp
  have v := restore e g t
  rwa [read_length] at v

end Rule30.Two.Reach.East.Archive
