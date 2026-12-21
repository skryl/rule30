import Rule30.LampStopCarrier29RimQuarterDuetBridgeFlow

/-! A prefix plus a set of allowed next trits describes an
arbitrary future. Each layer propagates this description soundly. When
all allowed trits agree at the output, a further symbol is fixed and the
following one becomes unconstrained. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Line
open Tap (Digit)

def alphabet : Trace := [cold,warm,hot]

structure Guard where
  known : Trace
  choices : Trace

def Guard.contains (a : Guard) (v : Trace) :=
  ∃q,q∈a.choices ∧ ∃w : Trace,v=a.known++q::w

def Guard.send (a : Guard) (p : Digit) :=
  a.choices.map fun q => emit (Tap.tick (Tap.effect p a.known) q)

def Guard.extend (a : Guard) (p : Digit) : Guard :=
  let z := a.send p
  let q := z.headD cold
  if z.all (· == q) then ⟨drive p a.known++[q],alphabet⟩
  else ⟨drive p a.known,z⟩

def Guard.pass : Guard → Program → Guard
  | a,[] => a
  | a,p::ps => (a.extend p).pass ps

variable {v w : Trace} {a : Guard} {p : Digit} {ps : Program}

theorem along (p : Digit) (v w : Trace) :
    drive p (v++w)=drive p v++drive (Tap.effect p v) w := by
  induction v generalizing p with
  | nil => rfl
  | cons q v ih =>
    rw [List.cons_append,drive,drive,List.cons_append,ih]
    rfl

theorem duration (p : Digit) (v : Trace) : (drive p v).length=v.length := by
  induction v generalizing p with
  | nil => rfl
  | cons q v ih => rw [drive,List.length_cons,List.length_cons,ih]

theorem Guard.bounds (a : Guard) (p : Digit) :
    (a.extend p).known.length≤a.known.length+1 := by
  unfold extend
  dsimp only
  split <;> simp [duration]

theorem Guard.covers (h : a.contains v) (l : a.known.length+1<v.length) (p : Digit) :
    (a.extend p).contains (drive p v) := by
  obtain ⟨q,e,w,rfl⟩ := h
  have f : emit (Tap.tick (Tap.effect p a.known) q)∈a.send p :=
    List.mem_map.mpr ⟨q,e,rfl⟩
  rw [along,drive]
  unfold extend
  dsimp only
  split
  · rename_i ok
    have z := beq_iff_eq.mp ((List.all_eq_true.mp ok) _ f)
    rw [z]
    generalize g : drive (Tap.tick (Tap.effect p a.known) q) w=u
    have t := duration (Tap.tick (Tap.effect p a.known) q) w
    rw [g] at t
    cases u with
    | nil => simp at t l;omega
    | cons r s => exact ⟨r,by cases r <;> simp [alphabet],s,by simp⟩
  exact ⟨_,f,_,rfl⟩

theorem Guard.through (h : a.contains v) (l : a.known.length+ps.length<v.length) :
    (a.pass ps).contains (travel ps v) := by
  induction ps generalizing a v with
  | nil => exact h
  | cons p ps ih =>
    rw [List.length_cons] at l
    rw [pass,travel]
    apply ih (Guard.covers h (by omega) p)
    rw [duration]
    have := a.bounds p
    omega

def root (b : Bool) : Guard := ⟨[],if b then [hot] else [cold,warm]⟩
def takeFrom (x : Row) (n m : Nat) :=
  trit x n 0::(List.range m).map (fun t => trit x n (t+1))

theorem opening (x : Row) (n m : Nat) :
    (root (x (1-↑n))).contains (takeFrom x n m) := by
  refine ⟨trit x n 0,?_,_,rfl⟩
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
  cases x (1-↑n) <;> cases x (2-↑n) <;> simp [root,Growth.triple]

theorem takeShows (x : Row) (n m : Nat) : Shows x n (takeFrom x n m) := by
  intro t l
  cases t with
  | zero => rfl
  | succ t => simp only [takeFrom,List.getElem_cons_succ,List.getElem_map,List.getElem_range]

theorem Guard.fixed {x : Row} {n : Nat} (h : a.contains v) (g : Shows x n v) (m : Nat) :
    Shows x n (a.known.take m) := by
  obtain ⟨q,e,w,rfl⟩ := h
  intro i l
  rw [List.length_take] at l
  rw [List.getElem_take]
  have z := g i (by rw [List.length_append];omega)
  rwa [List.getElem_append_left (by omega)] at z

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
