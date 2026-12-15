import Rule30.CompassGrowthCounterCursor

/-!
Throughout the ordinary execution the cursor lies in the occupied
span. A single cursor and a finite residue suffice to retain the
observer state between global reloads.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Cursor
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k) (c : State k) {s : Nat → Crop}

theorem seed : Ready (code.row (input p c)) (-↑(start (input p c)).bound) := by
  rw [prepare,started]
  exact ready (program p) (w:=0) Scale.Fresh.single (save p c)

theorem endpoints (t : Nat) :
    let w := input p c
    let y := run (code.row w) t
    let l := -↑(start w).bound-(t:Int)
    y l=true ∧ y (↑t)=true ∧ ∀ i, i<l ∨ (t:Int)<i → y i=false := by
  let x := code.row (input p c)
  let r := (start (input p c)).bound
  have a : Ready x (-↑r) := seed p c
  have z := a.after t
  have b : Top x := by rw [show x=_ from prepare p c];exact upper p c
  have e := z.edge.1
  have f := (b.after t).1
  rw [Ruler.frame,show -(r:Int)-2*↑t+↑t= -↑r-(t:Int) by omega] at e
  rw [Ruler.frame,Int.zero_add] at f
  refine ⟨e,f,?_⟩
  intro i hi
  change i< -(r:Int)-↑t ∨ ↑t<i at hi
  have h : Ruler.frame x t (i-↑t)=false := by
    rcases hi with g|g
    · exact z.edge.2 _ (by omega)
    exact z.high _ (by omega)
  rw [Ruler.frame,Int.sub_add_cancel] at h
  exact h

theorem reload (a : Stream s (code.row (input p c))) (t : Nat)
    (q : remaining s 1 t=0) :
    jump (align (s t))<256*((start (input p c)).bound+2*t) := by
  let w := input p c
  let x := code.row w
  let u := start w
  have g : Live p c u := by unfold u w;rw [started];exact installed p c
  have b : Top x := by unfold x w;rw [prepare];exact upper p c
  have e : u.data=Ruler.frame x 0 := (Ruler.origin _).symm
  obtain ⟨n,j⟩ := (due g a.motion b e t).mp q
  rw [date,Nat.zero_add] at j
  let v := visit w n
  have y : Ready v.data (-↑v.width) := Fast.post_ready (g.trajectory n).1
  have f : v.data=Ruler.frame x t := by rw [j];exact (g.visits n).1
  obtain ⟨_,_,_,h⟩ := observe (a.motion t) b y f
  have d : Ready v.data (-↑(u.bound+2*t:Nat)) := by
    rw [f,show -↑(u.bound+2*t:Nat)= -(u.bound:Int)-2*↑t by omega]
    exact (seed p c).after t
  have z : v.width=u.bound+2*t :=
    (measured y (Nat.le_max_left _ (u.bound+2*t))).symm.trans
      (measured d (Nat.le_max_right _ _))
  rw [h]
  change jump v<256*(u.bound+2*t)
  rw [←z]
  exact small p c n

theorem inside (a : Stream s (code.row (input p c))) (t : Nat) :
    -↑(start (input p c)).bound-(t:Int)≤(track s t).site ∧ (track s t).site≤0 := by
  induction t with
  | zero =>
    change -↑(start (input p c)).bound-(↑(0:Nat):Int)≤0 ∧ (0:Int)≤0
    omega
  | succ t ih =>
    have eq := follows s t
    by_cases h : remaining s 1 t=0
    · have l := reload p c a t h
      rw [track,advance,eq,mark_contact,decide_eq_true h,if_pos rfl]
      simp only [mark]
      omega
    have y : (track s t).contact=false := by rw [eq,mark_contact,decide_eq_false h]
    have g := (local_step (s t) _ y).2
    have u : (track s (t+1)).site≤0 := by rw [follows,mark];simp
    have d : (track s (t+1)).site=(track s t).site ∨
        (track s (t+1)).site=(track s t).site+1 := g
    omega

theorem exact (a : Stream s (code.row (input p c))) (t : Nat) :
    fire (s t) (track s t)=true ↔
      ∃ n, t=tickAt (input p c) n ∧ Two.stopped p (source p c n) := by
  rw [same_alarm]
  exact Clock.exact p c a t

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Cursor
