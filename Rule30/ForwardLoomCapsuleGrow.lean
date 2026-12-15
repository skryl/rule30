import Rule30.ForwardLoomCapsuleQueue

/-! The same clock continues for all commands, without splicing
at the append. The positive tape grows by one bit on each move. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Triad (iterateAdd)
open Ruler (frame)

def tail (i : Nat) := List.replicate i true
def transit (i : Nat) := cost program (3*i) true (tail i)
def stamp : Nat → Nat
  | 0 => 0
  | i+1 => stamp i+transit i
def state (v : Bool) := iterateSource CTS.next (source v)
def signalled (v : Bool) := ∃ i, (state v i).tape.take 2=packet

variable (n i : Nat)

theorem rep : tail i++packet=tail (i+2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change true::(tail i++packet)=true::tail (i+2)
    rw [ih]

theorem increase : stamp i<stamp (i+1) := by
  have u := (crossed program (3*i) true (tail i)).1
  rw [stamp,transit]
  omega

theorem times : i≤stamp i := by
  induction i with
  | zero => omega
  | succ i ih => have := increase i;omega

theorem tape : (state true i).tape=tail (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : state true (i+1)=CTS.next (state true i) := iterateAdd _ _ _ _
    rw [h,CTS.next,ih]
    exact rep i

theorem grows : ¬Halts CTS.next CTS.halted (source true) := by
  rintro ⟨k,e⟩
  change (state true k).tape=[] at e
  rw [tape] at e
  contradiction

theorem drained : (state false (i+1)).tape=[] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : state false (i+1+1)=CTS.next (state false (i+1)) := iterateAdd _ _ _ _
    rw [h,CTS.next,ih]
    exact ih

theorem flag (v : Bool) : signalled v ↔ v=true := by
  cases v with
  | true => exact iff_of_true ⟨1,rfl⟩ rfl
  | false =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    cases i with
    | zero => contradiction
    | succ i => rw [drained] at h;contradiction

theorem age : (reader n true).E+stamp i=launch (3*i) (tail (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have v := (crossed program (3*i) true (tail i)).2
    rw [stamp,←Nat.add_assoc,ih,show 3*(i+1)=3*i+3 by omega,←rep]
    exact v

theorem growing :
    let c := reader n true
    let y := frame (board n true) (2*stamp i)
    (state true i).tape.length=i+1 ∧
    (∀k w,c.parse y k w=true ↔ k=3*i ∧ w=(state true i).tape) ∧
    c.table 2 y=packet ∧
    ∀t,c.RawMove (Fast.shape program) y t ↔ t=transit i := by
  dsimp only
  rw [tape]
  refine ⟨by simp [tail],(reader n true).parsed (age n i),?_,?_⟩
  · exact (reader n true).rawRead (loaded n true) (stamp i)
  exact (reader n true).rawMove (loaded n true)
    (show (reader n true).E+stamp i=launch (3*i) (true::tail i) from age n i)

end Rule30.ForwardLoom.Capsule
