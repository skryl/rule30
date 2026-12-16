import Rule30.TrackLyricIntervalHead

/-! Read the actual phase-four and phase-five heads of the first
regenerated tape. The active cell at site seven gives the phase-four
bit. Site two retains its running conjunction through every selection.
The date computation below is for verification only. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave (Machine)
set_option Elab.async false
set_option maxHeartbeats 1200000

def command (w : Word) (i : Nat) := 20*w.length+8*(2*i+1)
def state (w : Word) (j : Nat) := iterateSource CTS.next (source w) j
def writing (w : Word) (j : Nat) : Word :=
  if (state w j).tape.head?=some true then (Latch.table payload).rules (state w j).phase else []

theorem cost (w : Word) : Weave.cost step.compile (false,w)=20*w.length := by
  have d : (Weave.middle (w.flatMap (step.compile.write false))).length=12*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append,
        ←Weave.middle,←Weave.middle,ih,
        show (Weave.middle (step.compile.write false a)).length=12 by cases a <;> rfl,
        List.length_cons]
      omega
  unfold Weave.cost Weave.stream
  dsimp only
  rw [d]
  omega

variable {w : Word} {i : Nat}

theorem twoCells (l : i<w.length) :
    (Weave.input w)[8*i]?=some (!w[i]) ∧ (Weave.input w)[8*i+1]?=some w[i] := by
  induction w generalizing i with
  | nil => simp at l
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    cases i with
    | zero => cases b <;> exact ⟨rfl,rfl⟩
    | succ i =>
      have e : (Weave.letter b).length=8 := by cases b <;> rfl
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),e,
        show 8*(i+1)-8=8*i by omega,show 8*(i+1)+1-8=8*i+1 by omega]
      exact ih (by simp at l;omega)

theorem regenerated (h : w.length%4=1) :
    state w (20*w.length)=Weave.start step.compile (true,thin w) := by
  have z := Weave.step step.compile (false,w)
  rw [cost,Machine.exactly,show step.turn (false,w)=_ from Latch.halve payload w,
    decide_eq_true (by omega : w.length%2=1)] at z
  exact z

theorem pair (h : w.length%4=1) (l : 4*i+2<w.length) :
    let j := command w i
    (state w j).phase.val=4 ∧ (state w j).tape.head?=some (!w[4*i+2]) ∧
    (state w (j+1)).phase.val=5 ∧ (state w (j+1)).tape.head?=some w[4*i+2] := by
  let s := Weave.start step.compile (true,thin w)
  have r : 2*i+1<(thin w).length := by rw [thin_length];omega
  have a : (thin w)[2*i+1]=w[4*i+2] := by
    have g := thin_at w (2*i+1)
    rw [show 2*(2*i+1)=4*i+2 by omega,List.getElem?_eq_getElem r,
      List.getElem?_eq_getElem l] at g
    exact Option.some.inj g
  have len : s.tape.length=8*(thin w).length := Weave.length _
  have p := Timing.cut s (8*(2*i+1)) (by omega)
  have q := Timing.cut s (8*(2*i+1)+1) (by omega)
  obtain ⟨b,c⟩ := twoCells r
  rw [a] at b c
  have z := regenerated h
  unfold state at z
  dsimp only [command,state]
  rw [Nat.add_assoc,Code.plus,Code.plus,z]
  refine ⟨?_,p.2.trans b,?_,q.2.trans c⟩
  · rw [p.1]
    change (4+8*(2*i+1))%8=4
    omega
  rw [q.1]
  change (4+(8*(2*i+1)+1))%8=5
  omega

theorem physical (h : w.length%4=1) (l : 4*i+2<w.length) (u : Word) :
    let k := 6*i+4
    let x := run ((mount w).row u) (524288*k)
    let y := run ((mount w).row u) (524288*(k+1))
    let j := command w i
    (state w j).tape.head?=some (x 7) ∧
    (state w (j+1)).tape.head?=some (!x 7) ∧
    y 2=(x 2 && !(x 7)) ∧ (writing w (j+1)).length=(if x 7 then 0 else 36) := by
  obtain ⟨a,_,c⟩ := read h u l
  obtain ⟨_,f,g,b⟩ := pair h l
  dsimp only
  rw [a,Bool.not_not,c,writing,b]
  refine ⟨f,rfl,rfl,?_⟩
  have z : (state w (command w i+1)).phase=⟨5,by decide⟩ := Fin.ext g
  rw [z]
  cases w[4*i+2] <;> rfl

end Rule30.TrackLyric.Interval
