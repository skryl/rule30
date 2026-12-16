import Rule30.QueueVetoConvoyVeto

/-! Read the third symbol at impact, without the remaining tape.
All candidate Binary rows with the same head and trailer have the
same open flight corridor. They need not be visited by this run.
Only the actual date is claimed to have the prepared gate below it. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CyclicScan

def candidate (c : Clock) (i : Nat) (v : Word) := c.row (age i v-c.E)

theorem Aligned.same {c : Clock} {w : Slot} (h : Aligned c w) (d : Bool) (u : Word) :
    ∀i>w.l, candidate c w.i (w.a::false::d::u) i=
      candidate c w.i [w.a,false,false] i := by
  intro i p
  have f : ∀ m, age w.i [w.a,false,false]+m-c.E=age w.i [w.a,false,false]-c.E+m :=
    fun m => by have := budget h [w.a,false,false];omega
  rw [candidate,candidate,vetoAge,f,c.periodic _ _ _ _ (by rw [h.rays.2.2];exact p)]

variable (b : Bool) (n j : Nat) (l : j≤n+1)
include l

theorem band (d : Bool) (u : Word) :
    let w := trial b n j
    let c := clock b n
    let x := candidate c w.i (w.a::false::d::u)
    x w.l=d ∧ ∀i>w.l, x i=frame (ready b n).c.x w.t i := by
  let w := trial b n j
  let c := clock b n
  have h : Aligned c w := aligned b n j l
  obtain ⟨v,z⟩ := senses b n j l
  rw [←(measured b n j l).1] at z
  have r : frame (ready b n).c.x w.t=candidate c w.i (w.a::false::control b n j::v) := by
    change frame (ready b n).c.x (date b n j)=
      frame (ready b n).c.x (stride*(age (index n j) _-(clock b n).E))
    rw [date,epoch,z]
  refine ⟨?_,fun i p => ?_⟩
  · have m := h.third d u
    rw [h.rays.2.2] at m
    exact m
  rw [r,h.same _ _ i p,h.same (control b n j) v i p]

theorem bearing (d : Bool) (u : Word) (k : Nat) (f : k≤flight (trial b n j).g) :
    let w := trial b n j
    let c := clock b n
    let x := candidate c w.i (w.a::false::d::u)
    frame x k w.l=d ∧ frame x k (w.r-2*↑k)=w.a ∧
    ∀i,w.l<i → i<w.r-2*↑k → frame x k i=false := by
  let w := trial b n j
  let x := candidate (clock b n) w.i (w.a::false::d::u)
  let y := frame (ready b n).c.x w.t
  have z := (preserved b n j l).path
  obtain ⟨g,h⟩ := band b n j l d u
  change ∀i>w.l,x i=y i at h
  have e (i : Int) (p : w.l<i) : frame x k i=frame y k i :=
    Ruler.same (a:=i) (fun t a => h _ (by omega)) _ _ (Int.le_refl _)
  have v : w.l<w.r-2*↑k := by
    have := (Delivery.geometry z.positive).1
    unfold Slot.l toe w;omega
  obtain ⟨q,m,a⟩ := z.travel k f
  refine ⟨?_,(e _ v).trans q,fun i p r => (e _ p).trans (a i p r)⟩
  by_cases t : d=w.b
  · have g' (i : Int) (p : w.l≤i) : x i=y i := by
      by_cases b : w.l=i
      · subst i;exact g.trans (t.trans z.next.symm)
      exact h i (by omega)
    exact (Ruler.same g' k _ (Int.le_refl _)).trans (m.trans t.symm)
  have r : Rightmost x y w.l := ⟨fun s => t (g.symm.trans (s.trans z.next)),h⟩
  exact (Bool.eq_not_of_ne (Ruler.front r k).1).trans
    ((congrArg Bool.not m).trans (Bool.eq_not_of_ne t).symm)

theorem vetoed (u : Word) :
    let w := trial b n j
    let x := candidate (clock b n) w.i (w.a::false::w.b::u)
    lifted b n w (point b n (meetAt w) w.l)≠frame x (flight w.g) w.l := by
  let w := trial b n j
  have z : meeting (ready b n).c w w.l=w.b :=
    ((preserved b n j l).path.travel _ (Nat.le_refl _)).2.1
  dsimp only
  rw [lifted,Duet.change.bit,collision,z,(bearing b n j l w.b u _ (Nat.le_refl _)).1]
  simp

end Rule30.QueueVeto.Convoy
