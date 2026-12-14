import Rule30.WatchRelayAligned
import Rule30.PacketSpatial

/-!
A nonempty stage train can close onto itself. Iterating its compiler
from any terminal rail determines successively longer forced prefixes.
An exact return of the left half-row then implies eventual periodicity
by Rule 30 left permutivity.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Cycle

open Store FeedRail

def Same (p q : Rail) (n : Nat) := ∀ i<n,p i=q i

variable {p q : Rail} {n : Nat}

theorem Same.push (h : Same p q n) (c : Bool) : Same (shove p c) (shove q c) n := by
  have a : ∀ i≤n, pairs p (c,false) i=pairs q (c,false) i := by
    intro i
    induction i with
    | zero => intro;rfl
    | succ i ih => intro l;rw [pairs,pairs,h i l,ih (by omega)]
  intro i l
  exact congrArg Prod.fst (a i (by omega))

theorem Same.trace (h : Same p q n) (cs : List Bool) :
    Same (FeedRail.rewind cs p) (FeedRail.rewind cs q) n := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact ih.push c

theorem Same.prepend (h : Same p q n) (s : Stage) :
    Same (s.rail p) (s.rail q) (s.width+n) := by
  intro i hi
  rw [Stage.rail,Stage.rail,FeedRail.insert,FeedRail.insert]
  split
  · rfl
  exact h.trace _ _ (by omega)

theorem Same.program (h : Same p q n) (ss : List Stage) :
    Same (compile ss p) (compile ss q) (length ss+n) := by
  induction ss with
  | nil => rw [length,Nat.zero_add];exact h
  | cons s ss ih => rw [length,Nat.add_assoc];exact ih.prepend s

def stacked (ss : List Stage) : Nat → Rail
  | 0 => fun _ => false
  | k+1 => compile ss (stacked ss k)

def loop (ss : List Stage) : Rail := fun i => stacked ss (i+1) i

variable {ss : List Stage}

theorem sizes (ss : List Stage) : length ss≤cost ss ∧ (ss≠[] → 0<length ss) := by
  induction ss with
  | nil => simp [length,cost]
  | cons s ss ih =>
    rw [length,cost,Stage.width,Stage.duration,Stage.cut]
    omega

theorem force (ne : ss≠[]) (n m : Nat) (le : n≤m) :
    Same (stacked ss n) (stacked ss m) n := by
  induction n generalizing m with
  | zero => intro i l;omega
  | succ n ih =>
    obtain ⟨m,rfl⟩ : ∃ j,m=j+1 := ⟨m-1,by omega⟩
    have a := (ih m (by omega)).program ss
    have b := (sizes ss).2 ne
    intro i hi
    exact a i (by omega)

theorem first (ne : ss≠[]) (n : Nat) : Same (stacked ss n) (loop ss) n := by
  intro i hi
  exact (force ne (i+1) n hi i (by omega)).symm

theorem close (ss : List Stage) : compile ss (loop ss)=loop ss := by
  by_cases ne : ss=[]
  · rw [ne,compile]
  have l := (sizes ss).2 ne
  funext i
  exact ((first ne i).program ss i (by omega)).symm

def source (ss : List Stage) (w : Nat) := build (loop ss) (w <<< 1)

variable {w : Nat} {b : Bool}

theorem restore (h : Held w b) (ss : List Stage) :
    Held (finalWord ss w) (evaluate ss b) ∧
    shift (length ss) (run (source ss w) (cost ss))=source ss (finalWord ss w) := by
  have a := completes h ss (loop ss)
  rw [start,close,moved] at a
  exact a

open Diagonal.Packets.Spatial

def margin (ss : List Stage) := cost ss+length ss

theorem returns (h : Held w b) (ss : List Stage) (i : Int) (le : i≤ -↑(margin ss)) :
    Diagonal.Packets.Ground.right (source ss w) (cost ss) i=
    Diagonal.Packets.Ground.right (source ss w) 0 (i+↑(margin ss)) := by
  have g := congrFun (restore h ss).2 (i+↑(margin ss))
  rw [shift,show i+↑(margin ss)-↑(length ss)=i+↑(cost ss) by unfold margin;omega] at g
  rw [Diagonal.Packets.Ground.right,g,Diagonal.Packets.Ground.right,run,
    show (↑(0:Nat):Int)=0 from rfl,Int.add_zero,source,source,build,build,if_pos (by omega),if_pos (by omega)]

theorem tails (ne : ss≠[]) :
    ∃ a p : Nat, 0<p ∧ a+p≤margin ss+2^(2*cost ss) ∧
    ∀ j≥a,loop ss (j+p)=loop ss j := by
  have e := sizes ss
  have t := e.2 ne
  have h := determines (s:=0) (d:=margin ss) (t:=cost ss)
    (by unfold margin;omega) (by unfold margin;omega) (returns (literal_held false 0) ss)
  obtain ⟨a,p,u,v,f⟩ := h.repeats
  refine ⟨margin ss+a,p,u,by omega,?_⟩
  intro j hj
  have k := f (-↑j) (by omega)
  rw [show -↑j-↑p = -↑(j+p) by omega,source,Control.left,Control.left] at k
  exact k

end Rule30.Watched.Control.Fifteen.Relay.Cycle
