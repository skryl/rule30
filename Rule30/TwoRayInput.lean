import Rule30.TwoRayInterpreter

/-!
A fixed map from a binary record to a finite patch on blank tails.
It selects a starting phase once, according to the original fields.
The physical row is the moving view of the marker at that phase.
No later data or instruction is included by the compiler.
-/
namespace Rule30.Two.Ray.Stored
open Arithmetic Ruler
open Transit.Post (marker ray)

def input {m : Nat} (p : Table m) (c : State m) :=
  List.ofFn fun j : Fin (room c) => insert p (code p c) j.val

def phase (w : List Bool) := sync 0 (fun i => w[i]?.getD false) w.length

def start (a : Nat) : Int := 14-2*↑a

def patch (a : Nat) :=
  let bits := Packet.evolve (2^(2*a)) a
  List.ofFn fun i : Fin (2*a+1) => bits.testBit i.val

private def blank : Period := ⟨[false],by decide⟩

def encoder : Encoding where
  left := blank
  right := blank
  start w := start (phase w)
  data w := patch (phase w)

theorem bit (a i : Nat) :
    (Packet.evolve (2^(2*a)) a).testBit i=bank a (start a+i) := by
  have h : Packet.Has marker (start a) (i+1+2*a) (2^(2*a)) := by
    intro j _
    rw [Nat.testBit_two_pow,marker]
    exact decide_eq_decide.mpr (by unfold start;omega)
  have e := h.after (m:=i+1) a (Nat.le_refl _) i (by omega)
  rw [bank,frame,show start a+↑i+↑a=start a+↑a+↑i by omega]
  exact e

theorem encoded (w : List Bool) : encoder.row w=bank (phase w) := by
  let a := phase w
  funext i
  rw [Encoding.row]
  change (if i<start a then blank.read _ else let j := (i-start a).toNat
    if h : j<(patch a).length then (patch a).get ⟨j,h⟩ else blank.read _) = bank a i
  split
  · have h := (Transit.Post.edge.after a).2 (i+a) (by unfold start at *;omega)
    rw [show ∀ k, blank.read k=false by simp [blank,Period.read]]
    exact h.symm
  rename_i l
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,bit]
    rw [show start a+↑(i-start a).toNat=i by omega]
  rename_i b
  rw [patch,List.length_ofFn] at b
  rw [show ∀ k, blank.read k=false by simp [blank,Period.read]]
  exact (Transit.Post.empty a i (by unfold start at *;omega)).symm

variable {m : Nat} (p : Table m) (c : State m)

theorem phase_input : phase (input p c)=boot p c := by
  let w := insert p (code p c)
  let v := input p c
  have size : v.length=room c := List.length_ofFn
  have e : Agree (room c) (fun i => v[i]?.getD false) w := by
    intro i l
    dsimp only
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [v,input,List.getElem_ofFn,Option.getD_some]
    rfl
  change sync 0 (fun i => v[i]?.getD false) v.length=sync 0 w (room c)
  rw [size]
  apply Nat.le_antisymm
  · apply Ray.first
    exact fun i l => ((lock 0 w (room c)).2 _ l).trans (e _ l).symm
  apply Ray.first
  exact fun i l => ((lock 0 (fun i => v[i]?.getD false) (room c)).2 _ l).trans (e _ l)

theorem prepare : encoder.row (input p c)=bank (boot p c) := by
  rw [encoded,phase_input]

def date (w : List Bool) (n : Nat) := iterateSource advance (phase w) n-phase w

private theorem monotone (a n : Nat) : a≤iterateSource advance a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iterateSource]
    have := ih (advance a)
    have := progress a
    omega

theorem observed (w : List Bool) (n : Nat) :
    frame (encoder.row w) (date w n)=bank (iterateSource advance (phase w) n) := by
  rw [encoded,bank,← add,date,Nat.add_sub_of_le (monotone _ _)]
  rfl

theorem record (n : Nat) :
    let z := frame (encoder.row (input p c)) (date (input p c) n)
    ROM.decode (memory z) m=p ∧ pc z m=(iterateSource (step p) c n).pc := by
  dsimp only
  rw [observed,phase_input]
  exact stored _ _ _

theorem accepts :
    Halts (step p) (stopped p) c ↔ ∃ n,
      frame (encoder.row (input p c)) (date (input p c) n) (ray 6)=true := by
  simp only [observed,phase_input]
  exact correct p c

end Rule30.Two.Ray.Stored
