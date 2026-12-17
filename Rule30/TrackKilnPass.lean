import Rule30.TrackKilnProgram

/-!
Source-order readout. The physical arrays have fixed pitches. Joining
variable-length records for comparison with the source uses only one
local presence bit per record. This readout feeds no cell of the CA.
-/
namespace Rule30.TrackKiln.Unit
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 1500000

def takeY (z : Word) := z.take (if z[11]?.getD false then 20 else 12)
def takeX (z : Word) := z.take (if z[9]?.getD false then 16 else 8)

theorem records (a : Bool) :
    takeY (expanded a)=stream3 a ∧ takeX (result true a)=Weave.input (expansion a) ∧
    (expanded a)[11]?=some a ∧ (result true a)[9]?=some a := by
  decide +revert +kernel

def gather (x : Row) (pitch n : Nat) (j : Int) (len : Nat) (f : Word → Word) : Word :=
  (List.range len).flatMap fun i : Nat => f (slice x (j+pitch*i) n)

private theorem stitch {x : Row} {pitch n : Nat} {j : Int} {f : Bool → Word} {w : Word}
    (h : Blocks x pitch n j f w) (g : Word → Word) (k : Bool → Word) (e : ∀a,g (f a)=k a) :
    gather x pitch n j w.length g=w.flatMap k := by
  have s : (List.range w.length).map (fun i : Nat => g (slice x (j+pitch*i) n))=w.map k := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    rw [h i _ (List.getElem?_eq_getElem (by simpa using hj)),e]
  exact congrArg List.flatten s

theorem steps (w : Word) :
    Blocks (board w) 170 8 123 X w ∧
    Blocks (run (board w) 17) 170 12 114 Y w ∧
    Blocks (run (board w) 30) 340 8 109 X (Track.thin w) ∧
    Blocks (run (board w) 59) 340 20 83 expanded (Track.thin w) ∧
    Blocks (run (board w) 77) 680 16 ((77:Int)+340) (result true) (selected w) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i a h
    rw [show 123+(↑(170:Nat):Int)*↑i=base i+123 by unfold base;omega]
    exact (unedited h).1
  · intro i a h
    rw [show 114+(↑(170:Nat):Int)*↑i=base i+114 by unfold base;omega]
    exact (unedited h).2.1
  · intro i a h
    rw [Track.thin_at] at h
    rw [show 109+(↑(340:Nat):Int)*↑i=base (2*i)+109 by unfold base;omega]
    have d := (unedited h).2.2.1
    rwa [output,if_pos (by simp [allow])] at d
  · intro i a h
    rw [Track.thin_at] at h
    rw [show 83+(↑(340:Nat):Int)*↑i=base (2*i)+83 by unfold base;omega]
    exact ((unedited h).2.2.2 (by simp [allow])).1
  · intro i a h
    rw [position] at h
    rw [show (77:Int)+340+(↑(680:Nat):Int)*↑i=base (4*i+2)+77 by unfold base;omega]
    have d := ((unedited h).2.2.2 (by unfold allow;apply decide_eq_true;omega)).2
    rwa [show keep (4*i+2)=true by unfold keep;apply decide_eq_true;omega] at d

private theorem glue (v : Word) :
    v.flatMap (fun a => Weave.input (expansion a))=Weave.input (v.flatMap expansion) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [Weave.input,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]

/-- Four generations, with no interventions. The source counts are for
comparison only. All Rule 30 dates and pitches are independent of w. -/
theorem fourPasses (w : Word) (h : w.length%2=1) :
    let x := board w
    let m := (w.length+1)/2
    sample x 170 8 123 w.length=(source program w).tape ∧
    sample (run x 17) 170 12 114 w.length=(after program w (8*w.length)).tape ∧
    sample (run x 30) 340 8 109 m=(after program w (20*w.length)).tape ∧
    gather (run x 59) 340 20 83 m takeY=(after program w (elapsed3 w)).tape ∧
    gather (run x 77) 680 16 417 (m/2) takeX=(after program w (elapsed4 w)).tape := by
  dsimp only
  obtain ⟨a,b,c,d,e⟩ := steps w
  have n : (selected w).length=(Track.thin w).length/2 := by
    rw [selected,Track.thin_length,List.length_tail]
    omega
  have y := stitch d takeY stream3 (fun a => (records a).1)
  have z := stitch e takeX (fun a => Weave.input (expansion a)) (fun a => (records a).2.1)
  rw [glue,n] at z
  rw [sourceWrite,sourceRead,third _ h,fourth _ h,←Track.thin_length]
  exact ⟨a.collect,b.collect,c.collect,y,z⟩

end Rule30.TrackKiln.Unit
