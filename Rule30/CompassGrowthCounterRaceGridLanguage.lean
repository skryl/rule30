import Rule30.CompassGrowthCounterRaceGridCode
import Rule30.CompassTriadFinite
import Rule30.CompassRingColorUpper

/-!
At every size n the left halves have n+1 distinguishable
residual languages. The same counting argument also applies
to the ordinary binary input of the two-counter program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Pulse (Word)
open Ring.Peak.Color (regular)

def block (n i : Nat) : Word := List.replicate i true++List.replicate (n-i) false
def input (n i j : Nat) := block n i ++ block n j

variable {n i j : Nat}

theorem blockSize (l : i≤n) : (block n i).length=n := by
  simp [block,Nat.add_sub_of_le l]

theorem weight (n i : Nat) : (block n i).count true=i := by
  simp [block,List.count_replicate]

theorem parse (l : i≤n) (r : j≤n) :
    (input n i j).length=2*n ∧ width (input n i j)=n ∧
    fst (input n i j)=i ∧ snd (input n i j)=j := by
  have g : (input n i j).length=2*n := by
    rw [input,List.length_append,blockSize l,blockSize r];omega
  have p : width (input n i j)=n := by rw [width,g];omega
  refine ⟨g,p,?_,?_⟩
  · rw [fst,p,input,List.take_left' (blockSize l),weight]
  rw [snd,p,input,List.drop_left' (blockSize l),weight]

theorem hit (l : i≤n) (r : j≤n) : detects (input n i j) ↔ j≤i := by
  obtain ⟨_,_,x,y⟩ := parse l r
  rw [classification,x,y]

theorem transcript (l : i≤n) (r : j≤n) :
    code.row (input n i j)=(board n i j).initial ∧
    source (input n i j)=root (firstX i) (firstY n j) ∧
    boot (input n i j)=mark .enter (east (firstX i)) := by
  obtain ⟨_,w,x,y⟩ := parse l r
  simp only [encoded,load,source,boot,w,x,y,true_and]

theorem nonregular (u v : Nat → Nat → Word) {L : Word → Prop}
    (h : ∀n,∀i≤n,∀j≤n,L (u n i++v n j) ↔ j≤i) : ¬regular L := by
  rintro ⟨S,⟨c⟩,x,step,flag,r⟩
  let n := c.size
  let state (i : Nat) := (u n i).foldl step x
  have force (i j : Nat) (a : i≤n) (d : j≤n) (e : state i=state j) : j≤i := by
    have g := (r _).mpr ((h n j d j d).mpr (Nat.le_refl _))
    apply (h n i a j d).mp
    apply (r _).mp
    rw [List.foldl_append] at g ⊢
    exact (congrArg (fun y => flag ((v n j).foldl step y)) e).trans g
  suffices n+1≤n by omega
  apply Triad.numbers (fun i => c.index (state i)) _ _ (fun _ _ => c.below _)
  intro i j a d e
  have g : state i=state j := c.distinct _ _ e
  exact Nat.le_antisymm (force _ _ (by omega) (by omega) g.symm)
      (force _ _ (by omega) (by omega) g)

theorem hardAlarm : ¬regular detects :=
  nonregular block block (fun _ _ l _ r => hit l r)

theorem hard : ¬regular accepts :=
  nonregular block block (fun _ _ l _ r => (realizes _).trans (hit l r))

def binary (w : Word) :=
  Halts single done (root (Growth.operands w).1 (Growth.operands w).2)

theorem joined (u v : Word) : Pulse.pack u []++v=Pulse.pack u v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [Pulse.pack,ih]

theorem hardSource : ¬regular binary := by
  apply nonregular (fun _ i => Pulse.pack (Four.Signed.digits (firstX i)) [])
    (fun n j => Four.Signed.digits (firstY n j))
  intro n i a j d
  rw [joined]
  simp only [binary, Growth.operands,Pulse.parsed,Tally.digits_eq]
  exact (grid a d).answer

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
