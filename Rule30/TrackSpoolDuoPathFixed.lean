import Rule30.TrackSpoolDuoPathJoint
import Rule30.TrackSpoolDuoTwinFixed

/-! The *interpreter's* first two instructions on a genuine fixed
eight-rule source input. Even a caller which halts immediately still
starts at interpreter label 3 and executes two positive decrements.
The source equivalence is unbounded. The physical alarm here tests
only two interpreter instructions and therefore never fires. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Fixed
open DoubleRelay.Bobbin Track
open HiddenTile.Register (detector)
open Twins.Fixed (four)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

def five : Fin Universal.size := ⟨5,by rw [Universal.size_eq];decide⟩
def ten : Fin Universal.size := ⟨10,by rw [Universal.size_eq];decide⟩

theorem step : Universal.program four=.decX five ten := by decide +kernel
theorem active : Universal.program five≠.halt := by decide +kernel

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

private theorem positive (n r : Nat) : 0<Universal.field n r := by
  induction n with
  | zero => rw [Universal.field];omega
  | succ n ih => rw [Universal.field];omega

theorem lower : 7≤Universal.number p s := by
  have h : List.ofFn p≠[] := fun e => by
    have a := List.ofFn_eq_nil_iff.mp e
    have := s.pc.isLt
    omega
  have g : 1≤Universal.data p := by
    obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil h
    rw [Universal.data,e,List.foldr_cons]
    cases a <;> apply positive
  have f := Nat.pow_le_pow_right (n:=7) (by decide) g
  unfold Universal.number Universal.pack
  repeat' first
    | exact f
    | refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

def start := Twins.Fixed.start p s
def input := Twin.initial (start p s)
def row := Joint.row Universal.program Universal.entry (input p s) (input p s)
def anchor := Joint.anchor Universal.program Universal.entry (input p s).length (input p s).length

theorem second :
    Two.step Universal.program (Two.step Universal.program (start p s))=
      ⟨five,Universal.number p s-2,0⟩ := by
  have := lower p s
  rw [start,Twins.Fixed.first,Two.step]
  simp [step,show Universal.number p s-1≠0 by omega]
  omega

theorem fit : Twin.Fit (start p s) (input p s) := by
  intro d
  rw [input,Twin.initial,Twin.size_append,Twin.size_repeat,Twin.size_repeat]
  cases d <;> simp [Twin.value]

theorem two :
    let y := CTS.initial Twin.Fixed.program (Twin.Fixed.seed p s)
    let t := start p s
    let u := input p s
    let q := Universal.entry
    let w₁ := Twin.advance Universal.program (Twin.compact t)
    let w₂ := Twin.advance Universal.program w₁
    let f := observe Universal.program q (row p s) (anchor p s)
      (symbols q u u).length u.length
    Result Universal.program t q u u (row p s) (anchor p s) ∧
    Switch.source Twin.Fixed.P (f 0)=y ∧
    Twin.read w₁=some ⟨four,Universal.number p s-1,0⟩ ∧
    Twin.read w₂=some ⟨five,Universal.number p s-2,0⟩ ∧
    (∀i,¬detector.fires (run (row p s) i)) ∧
    (Halts CTS.next CTS.halted y ↔ Halts (Two.step p) (Two.stopped p) s) := by
  have live : ¬Two.stopped Universal.program (Two.step Universal.program (start p s)) := by
    rw [start,Twins.Fixed.first]
    exact Twins.Fixed.active
  obtain ⟨a,_,_,_,e⟩ := Joint.two Universal.program (start p s) (fit p s) (fit p s)
    (Universal.active p s) live
  have b := a.2.2.2.2.2.2.2.1
  have c := a.2.2.2.2.2.2.2.2.1
  rw [second p s] at c
  rw [show Two.step Universal.program (start p s)=_ from Twins.Fixed.first p s] at b
  refine ⟨a,?_,b,c,?_,Twin.Fixed.correct p s⟩
  · exact congrArg (Switch.source Twin.Fixed.P) a.1
  intro i d
  have h := ((e i).mp d).2
  rw [second p s] at h
  exact active h

end Rule30.TrackSpool.Duo.Twins.Path.Fixed
