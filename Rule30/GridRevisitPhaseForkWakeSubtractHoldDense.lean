import Rule30.GridRevisitPhaseForkWakeSubtractHoldRead

/-!
Attach the moving register to any phase signal whose extra delay is
272*k. The western preimage uses only the nominal date. Each complete
block of 272 waiting ticks returns the clock to the same phase.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
open Arithmetic (Tape Unitriangular iterate)
open TrackSpool.Quotient.Delay hiding blank
open LampStop.Octave.Half.Band (Idle)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000

def clock (t i : Nat) := Table.clock (Table.back (t+2438)+i)
def pivot (j : Int) := j-3261-272
def mark (t : Nat) := t+2438+229
def arrival (t k : Nat) := mark t+272*k+14
def prepare (t : Nat) := rewind (clock t) (mark t) target
def mount (x : Row) (j : Int) (p t : Nat) : Row := fun i =>
  if i<pivot j then prepare t (pivot j-1-i).toNat else Subtract.board x j p t i
def snapshot (k : Nat) : Tape := flow First.pad.guide 14 (flow late (272*k) target)
def Ready (x : Row) (j : Int) (t k : Nat) (c : Bool) :=
  Time.west x (pivot j)=prepare t ∧
  Idle (clock t) x (pivot j) (mark t+272*k) ∧
  Strip (frame x (mark t+272*k)) (pivot j) (Table.size false c c) (Table.detail false c c)

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool}

theorem east (i : Int) (l : j≤i) : mount x j p t i=x i := by
  rw [mount,if_neg (by unfold pivot;omega),Subtract.east i l]

theorem periodic (t : Nat) : Periodic (prepare t) := by
  have h : Periodic Odometer.blank := ⟨0,1,by decide,fun _ _=>rfl⟩
  exact (h.rewind First.pad.guide 14).rewind (clock t) (mark t)

theorem common (j : Int) (t : Nat) : ∃a q : Nat,0<q ∧
    ∀(x y : Row) (p r : Nat) (i : Int),i<pivot j-↑a →
    mount x j p t (i-↑q)=mount y j r t i := by
  obtain ⟨a,q,h,l⟩ := periodic t
  refine ⟨a,q,h,?_⟩
  intro x y p r i w
  rw [mount,mount,if_pos (by omega),if_pos (by omega),
    show (pivot j-1-(i-↑q)).toNat=(pivot j-1-i).toNat+q by omega,l _ (by omega)]

theorem mounted (a : Fetch.Signal x j p (t+34*(8*k)) c) :
    Ready (mount x j p t) j t k c := by
  let y := Subtract.board x j p t
  let v := t+2438+34*(8*k)
  obtain ⟨s,z,_⟩ := Subtract.placed x j p t
  obtain ⟨g,f,r⟩ := Table.prepare s z (Table.transport a Subtract.east)
  rw [show Half.parity (8*k)=false by rw [Half.parity,decide_eq_false (by omega)]] at g
  have b : frame y v (j-3261+33)=c := (f 33 (entrance c).1).trans (entrance c).2.1
  have e : put (frame y v) (j-3261+33) c=frame y v := by
    funext i
    rw [put]
    split
    · subst i;exact b.symm
    rfl
  have w := Table.fly g f c
  change LampStop.Octave.Half.Band.Flight (fun i => Table.clock (0+i))
    (put (frame y v) (j-3261+33) c) (pivot j) 229 _ _ at w
  rw [e] at w
  have same (n : Nat) (i : Int) (l : pivot j≤i) :
      frame (mount x j p t) n i=frame y n i :=
    Ruler.same (fun u a => by rw [mount,if_neg (by omega)]) n i l
  have right (n : Nat) (h : n<v+229) : LampStop.Octave.Half.Band.Pair
      (clock t) (frame y n) (pivot j) n := by
    by_cases d : n<v
    · exact r n d
    have l := w.1 (n-v) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at l
    unfold LampStop.Octave.Half.Band.Pair at l ⊢
    rw [clock,Table.clock,show (Table.back (t+2438)+n)%68=(0+(n-v))%68 by
      unfold v Table.back at *;omega]
    exact l
  rw [Ready,show mark t+272*k=v+229 by unfold mark v;omega]
  refine ⟨?_,?_,?_⟩
  · funext i
    rw [Time.west,mount,if_pos (by omega),show (pivot j-1-(pivot j-1-↑i)).toNat=i by omega]
  · intro n l
    obtain ⟨z,h,f⟩ := right n l
    refine ⟨z,?_,f⟩
    intro i b
    rw [same _ _ (by omega)]
    exact h i b
  · intro i l
    rw [same _ _ (by omega),Ruler.add]
    exact w.2 i l

theorem roll {a b : Nat → Nat} {m : Nat}
    (h : ∀i, Delay.input a (m+i)=Delay.input b i) (n : Nat) (v : Tape) :
    flow a (m+n) v=flow b n (flow a m v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc]
    simp only [flow,ih,h]

theorem delayed (t n : Nat) (v : Tape) :
    flow (clock t) (mark t+n) v=flow late n (flow (clock t) (mark t) v) := by
  apply roll
  intro i
  simp only [Delay.input,late,idleClock,clock,Table.clock,
    show (Table.back (t+2438)+(mark t+i))%68=(603+(Loop.due 0+i))%68 by
      unfold mark Loop.due Table.back;omega]

theorem Ready.launch (h : Ready x j t k c) :
    let y := frame x (arrival t k)
    Time.west y (pivot j)=snapshot k ∧ Strip y (pivot j) 6 (First.pad.out c) := by
  let v := mark t+272*k
  let z := frame x v
  have a : First.pad.width+Table.size false c c=Table.size false c c := Nat.zero_add _
  have b : First.pad.advance c 0=Table.detail false c c := by simp [First.pad,Pad.advance]
  have s : Strip z (pivot j) (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    rw [a,b];exact h.2.2
  obtain ⟨f,w⟩ := First.pad.fly First.valid s
  change Idle First.pad.guide z (pivot j) 14 at f
  change Time.west (frame x (v+14)) (pivot j)=_ ∧ _
  unfold arrival
  rw [Ruler.add]
  refine ⟨?_,w⟩
  change Time.west (frame z 14) (pivot j)=_
  rw [Delay.physical f,show z=frame x (mark t+272*k) by rfl,Delay.physical h.2.1,h.1,
      delayed,prepare,recover]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
