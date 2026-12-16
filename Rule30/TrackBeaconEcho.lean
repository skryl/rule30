import Rule30.CompassQueueFastBand
import Rule30.CompassQueueEncoding
import Rule30.Pulse

/-! Erasing the origin of a moving read can erase the distinction
between all inputs of one program. The match below extends forever,
including the entire eastern half of the moving frame. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

def Echo (x y : Row) :=
  ∀ (b : Int) (T : Nat),∃D,T<D ∧ ∀t,∀i≥b,frame x (D+t) i=frame y t i

def Returns (x : Row) :=
  ∀b : Int,∃p,0<p ∧ ∀i≥b,frame x p i=x i

variable {x y : Row}

theorem Returns.multiple {b : Int} {p : Nat} (h : ∀i≥b,frame x p i=x i) (n : Nat) :
    ∀i≥b,frame x (p*n) i=x i := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    rw [Nat.mul_succ,Ruler.add]
    exact (Ruler.same ih _ _ hi).trans (h i hi)

theorem Returns.echo (h : Returns x) (m n : Nat) : Echo (frame x m) (frame x n) := by
  intro b T
  obtain ⟨p,hp,f⟩ := h b
  let L := p*(m+T+1)
  have a : m+T+1≤L := Nat.le_mul_of_pos_left _ hp
  refine ⟨L+n-m,by omega,?_⟩
  intro t i hi
  rw [←Ruler.add,←Ruler.add,show m+(L+n-m+t)=L+(n+t) by omega,Ruler.add x L]
  exact Ruler.same (Returns.multiple f _) _ i hi

theorem Returns.blank {L : Nat} (h : Pulse.Blank x L) : Returns x := by
  intro b
  refine ⟨Pulse.delay L (-b).toNat,Nat.two_pow_pos _,?_⟩
  intro i hi
  have f := Pulse.periodic h 0 (-b).toNat i (by omega)
  rw [Nat.zero_add,Pulse.start] at f
  exact f

theorem Returns.clock (q : Clock) : Returns q.x := by
  have west (j : Nat) : q.tap j≤q.d-↑j := by
    induction j with
    | zero => rw [Clock.tap];omega
    | succ j ih => have := q.decrease j;omega
  intro b
  let j := (q.d-b).toNat+1
  have r := west j
  refine ⟨q.P*2^j,Nat.mul_pos q.positive (Nat.two_pow_pos _),?_⟩
  intro i hi
  have a := q.periodic 0 j 1 i (by unfold j at *;omega)
  rw [Nat.mul_one,Nat.zero_add,q.zero] at a
  exact a

theorem sameOrbit (q : Clock) (m n : Nat) : Echo (q.row m) (q.row n) :=
  (Returns.clock q).echo _ _

theorem original (p : CTS.Program) (u v : List Bool) :
    Echo ((Rotor.Front.Pair.Compass.Queue.code p).row u)
      ((Rotor.Front.Pair.Compass.Queue.code p).row v) := by
  open Rotor.Front.Pair.Compass.Queue in
    rw [encoded,encoded,prepared,prepared]
    apply Returns.echo
    apply Returns.blank (L:=(data p).length+1)
    intro i hi
    apply HeadSplit.above
    omega

theorem Echo.physical (e : Echo x y) (b : Int) (T : Nat) :
    ∃D,T<D ∧ ∀(t : Nat) (i : Int),i≥b+↑t → run x (D+t) (i+↑D)=run y t i := by
  obtain ⟨D,d,h⟩ := e b T
  refine ⟨D,d,?_⟩
  intro t i hi
  have q := h t (i-↑t) (by omega)
  rw [frame,frame,show i-↑t+↑(D+t)=i+↑D by omega,Int.sub_add_cancel] at q
  exact q

end Rule30.TrackBeacon
