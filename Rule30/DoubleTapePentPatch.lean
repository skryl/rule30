import Rule30.DoubleTapePentStream

/-!
A finite succession of loops consumes exactly the sum of the loop
periods in lower tape cells. The header is a common 82-site window.
Both exteriors may be arbitrary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Ruler Routing.Op

variable {x y : Row} {q : State}

theorem Mode.window (h : Mode x q)
    (e : ∀ j : Int, -2≤j → j<80 → y j=x j) : Mode y q := by
  constructor
  · intro i hi
    have c : width q≤41 := (show ∀ s : State, width s≤41 by decide) q
    exact (e _ (by omega) (by omega)).trans (h.now i hi)
  intro k pos l i hi
  refine Eq.trans (light_cone ?_) (h.later k pos l i hi)
  unfold atLeg
  unfold lead at hi
  exact fun _ _ _ => e _ (by omega) (by omega)

namespace Stream

def Patch (p : Stream) (x : Row) (q : State) (n : Nat) :=
  (∀ j : Int, -2-↑(clock p n)≤j → j< -2 → x j=build p 0 n (j+2)) ∧
  (∀ j : Int, -2≤j → j<80 → x j=select (seed 4) q j)

variable {p : Stream} {i n : Nat}

theorem total (p : Stream) (i n : Nat) :
    Pins (tape p i) (clock p (i+n)-clock p i) (build p i n) := by
  induction n generalizing i with
  | zero => intro j lo hi;simp at lo;omega
  | succ n ih =>
    have l := later p (i+1) n
    rw [show i+1+n=i+(n+1) by omega,show clock p (i+1)=clock p i+(p i).period from rfl] at l
    have v := (p i).preserve (ih (i+1))
    rw [show i+1+n=i+(n+1) by omega,show clock p (i+1)=clock p i+(p i).period from rfl] at v
    intro j lo hi
    rw [supply p i j hi,build]
    exact v j (by omega) hi

theorem Patch.complete (h : Patch p x q n) :
    ∃ y, Ready p 0 y q ∧ ∀ j : Int, -2-↑(clock p n)≤j → x j=y j := by
  let y : Row := fun j => if j< -2 then tape p 0 (j+2) else x j
  refine ⟨y,⟨?_,((seed_ready 4).select q).window ?_⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=tape p 0 (j+ -2+2) from if_pos (by omega),
      show j+ -2+2=j by omega]
  · intro j lo hi
    exact (if_neg (by omega) : y j=x j).trans (h.2 j lo hi)
  intro j lo
  unfold y
  split
  · have e := total p 0 n
    rw [Nat.zero_add,show clock p 0=0 by rfl,Nat.sub_zero] at e
    exact (h.1 j lo (by omega)).trans (e (j+2) (by omega) (by omega)).symm
  rfl

theorem Patch.correct (h : Patch p x q n) (le : i≤n) :
    Mode (run x (clock p i)) (state p q i) ∧
      (i<n → (p i).Trace (run x (clock p i)) (state p q i)) := by
  obtain ⟨y,a,e⟩ := h.complete
  have live (j : Nat) : Ready p j (run y (clock p j)) (state p q j) := by
    induction j with
    | zero => rw [clock,run,state];exact a
    | succ j ih => rw [clock,Rule30.run_add,state];exact ih.step.2
  have less (k : Nat) (lk : k≤n) : clock p k≤clock p n := by
    have r := later p k (n-k)
    rw [Nat.add_sub_of_le lk] at r
    omega
  have eq (t : Nat) (j : Int) (lo : -2-↑(clock p n)+↑t≤j) : run x t j=run y t j := by
    have v := Ruler.same e t (j-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at v
  have ph := (live i).2.copy (y:=run x (clock p i))
    (fun _ _ => eq _ _ (by have := less i le;omega))
  refine ⟨ph,fun lt => ?_⟩
  have t := (live i).step.1
  have bound := less (i+1) lt
  rw [clock,Loop.period] at bound
  refine ⟨ph,?_,?_,?_⟩
  · intro j hi
    refine (t.entered j hi).trans ?_
    unfold port
    rw [Three.Cards.port.ray,Three.Cards.port.ray]
    unfold shift frame
    rw [←Rule30.run_add,←Rule30.run_add]
    exact (eq _ _ (by omega)).symm
  · intro j hi
    refine (t.answer j hi).trans ?_
    unfold Loop.after port Three.Cards.port
    rw [←Recurrent.frame_add,←Recurrent.frame_add]
    rw [←Three.Cards.port,←Three.Cards.port,Three.Cards.port.ray,Three.Cards.port.ray]
    unfold shift frame
    rw [←Rule30.run_add,←Rule30.run_add]
    exact (eq _ _ (by omega)).symm
  apply t.output.copy
  intro j lo
  rw [←Rule30.run_add,←Rule30.run_add,Loop.period]
  exact eq _ _ (by omega)

theorem Patch.read (h : Patch p x q n) (le : i≤n) :
    Pent.read (run x (clock p i))=state p q i := (h.correct le).1.readout

end Stream
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
