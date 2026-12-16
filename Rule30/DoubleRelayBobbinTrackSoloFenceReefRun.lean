import Rule30.DoubleRelayBobbinTrackSoloFenceReefUniversal

/-! Finite ternary programs with one common control for all input values. Any later state can be altered independently of the remaining instructions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Script
open Routing Cmd

def field : List Cmd → Row
  | [] => fun i => stock (i+2)
  | c::cs => (op c).load (field cs)

def Ready (x : Row) (d : Int) (cs : List Cmd) := Op.LeftEq (atSite x d) (field cs)

/-- The controller touches only sites strictly below the input.
All three input bits and the eastern material come from y. -/
def load (d : Int) (cs : List Cmd) (y : Row) : Row :=
  fun i => if i<d then field cs (i-d) else y i

def ticks (cs : List Cmd) := 6*cs.length
def drift (cs : List Cmd) : Int := 3*↑cs.length

theorem loaded (d : Int) (cs : List Cmd) (y : Row) : Ready (load d cs y) d cs := by
  intro i h
  rw [atSite,load,if_pos (by omega),show d+i-d=i by omega]

variable {x y : Row} {d : Int} {q : Token} {c : Cmd} {cs : List Cmd}

theorem east {i : Int} (h : d≤i) : load d cs y i=y i :=
  if_neg (by omega)

theorem input (d : Int) (cs : List Cmd) (y : Row) :
    result (load d cs y) d=result y d := by
  rw [result,result,east (by omega),east (by omega),east (by omega)]

theorem Ready.alter (h : Ready x d cs) (e : ∀i<d,y i=x i) : Ready y d cs := by
  intro i l
  rw [atSite,e _ (by omega)]
  exact h i l

theorem Ready.stop (h : Ready x d []) : Base x d := by
  intro i l
  have a := h (i-d) (by omega)
  rw [atSite,show d+(i-d)=i by omega] at a
  exact a

theorem Ready.next (h : Ready x d (c::cs)) :
    (op c).Present (atSite x d) ∧ Ready (run x 6) (d-3) cs := by
  have a : Op.LeftEq (atSite x d) ((op c).load (field cs)) := h
  have e := Op.readied (safe c) a
  rw [turn] at e
  exact e

theorem Ready.prefix {bs : List Cmd} (h : Ready x d (cs++bs)) :
    Ready (run x (ticks cs)) (d-drift cs) bs := by
  induction cs generalizing x d with
  | nil => simpa [ticks,drift,run] using h
  | cons c cs ih =>
    rw [List.cons_append] at h
    rw [ticks,drift,List.length_cons,show 6*(cs.length+1)=6+ticks cs by unfold ticks;omega,
      show d-3*↑(cs.length+1)=d-3-drift cs by unfold drift;omega,run_add]
    exact ih h.next.2

theorem Ready.exec {bs : List Cmd} (h : Ready x d (cs++bs)) (m : Holds x d q) :
    Holds (run x (ticks cs)) (d-drift cs) (eval cs q) := by
  induction cs generalizing x d q with
  | nil => simpa [ticks,drift,run,eval] using m
  | cons c cs ih =>
    rw [List.cons_append] at h
    rw [ticks,drift,List.length_cons,show 6*(cs.length+1)=6+ticks cs by unfold ticks;omega,
      show d-3*↑(cs.length+1)=d-3-drift cs by unfold drift;omega,run_add,eval]
    exact ih h.next.2 (m.after h.next.1)

theorem Ready.finish (h : Ready x d cs) : Base (run x (ticks cs)) (d-drift cs) :=
  (Ready.prefix (bs:=[]) (by simpa using h)).stop

theorem Ready.value (h : Ready x d cs) (m : Holds x d q) :
    result (run x (ticks cs)) (d-drift cs)=bit (eval cs q) :=
  (Ready.exec (bs:=[]) (by simpa using h) m).out

theorem Ready.sample (h : Ready x d (select::cs)) :
    result (run x (ticks (select::cs))) (d-drift (select::cs))=
      bit (eval cs (token (result x d))) := by
  rw [ticks,drift,List.length_cons,show 6*(cs.length+1)=6+ticks cs by unfold ticks;omega,
      show d-3*↑(cs.length+1)=d-3-drift cs by unfold drift;omega,run_add]
  exact h.next.2.value (capture h.next.1)

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
