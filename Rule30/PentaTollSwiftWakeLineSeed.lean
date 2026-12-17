import Rule30.PentaTollSwiftWakeLine
import Rule30.DoubleTapeRepeat

/-!
A finite seed with two blank tails. Only the first two turns per
input bit are retained. The right-moving return of that whole
finite interval supplies the same operations at every later hop.
The delay depends only on the input width.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def duration (n : Nat) := 139074*n
def lag (n : Nat) := 2^(duration n+7)
def base (n m : Nat) := lag n*m

def seed (w : List Bool) : Row := fun i =>
  if i< -↑(duration w.length) then false else initial w i

def machine : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := -↑(duration w.length)
  data w := List.ofFn (fun j : Fin (duration w.length+8) =>
    initial w (-↑(duration w.length)+↑j.val))

theorem size (w : List Bool) : (machine.data w).length=139074*w.length+8 := by
  rw [machine,List.length_ofFn]
  rfl

theorem clear (w : List Bool) : Clear (seed w) 7 := by
  intro i l
  rw [seed,if_neg (by omega),initial,Toll.row,if_neg (by omega),if_neg (by omega)]

theorem built (w : List Bool) : machine.row w=seed w := by
  funext i
  rw [Encoding.row]
  simp only [machine,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [seed,if_pos (by omega)]
    simp [Period.read]
  split
  · rw [seed,if_neg (by omega),show -↑(duration w.length)+(↑(i- -↑(duration w.length)).toNat:Int)=i by omega]
  rw [clear w i (by omega)]
  simp [Period.read]

theorem room (n : Nat) : duration n<lag n := by
  have v : duration n+7<2^(duration n+7) := Nat.lt_two_pow_self
  unfold lag
  omega

theorem restored (w : List Bool) :
    Rotor.Front.Pair.Compass.DoubleTape.Returns (seed w) (-↑(duration w.length)) (lag w.length) := by
  have a : Rotor.Front.Pair.Compass.DoubleTape.Returns (seed w) 7 1 := by
    intro j l
    by_cases e : j=7
    · subst j
      exact (dark (clear w) 1).1
    exact ((dark (clear w) 1).2 j (by omega)).trans (clear w j (by omega)).symm
  have g := a.deep (duration w.length+7)
  rw [Nat.one_mul,show (7:Int)-↑(duration w.length+7:Nat)= -↑(duration w.length) by omega] at g
  exact g

def node (w : List Bool) (m : Nat) := Ruler.frame (seed w) (base w.length m)

/-- All nodes are intervals of the one orbit from the given finite seed. -/
theorem physical (w : List Bool) (m t : Nat) (i : Int) :
    run (node w m) t i=run (seed w) (base w.length m+t) (↑(base w.length m)+i) := by
  have a := congrFun (Ruler.add (seed w) (base w.length m) t) (i-t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑t+↑(base w.length m+t:Nat)=↑(base w.length m)+i by omega] at a
  exact a.symm

/-- Only a lower light-cone bound is needed. -/
theorem same (w : List Bool) (m t : Nat) (i : Int)
    (l : -↑(duration w.length)≤i-t) :
    run (node w m) t i=run (initial w) t i := by
  apply light_cone
  intro j a _
  have h := (restored w).repeatAt m 0 j (by omega)
  rw [Nat.add_zero,Ruler.origin] at h
  exact h.trans (by rw [seed,if_neg (by omega)])

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
