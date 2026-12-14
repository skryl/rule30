import Rule30.WatchHeadSplitLatch
import Rule30.Packet

/-!
For a total of five units at width three, the direction and lap
taps are neighbors. Over 1088 ticks the direction toggles and
controls the lap bit directly. The two phases of the lap update
hold that bit and complement it, respectively. It then controls
a third arbitrary raw bit on the next active launch.
-/
namespace Rule30.HeadSplit
open HeadContact Packet
open Ruler (frame)

def exampleSource := source 3 5

private theorem header_bits (m : Nat) :
    Has (header 3 5) (-14) m 0x6c000 := by
  intro i _
  by_cases p : i<19
  · have a : ∀ i : Fin 19, (0x6c000:Nat).testBit i.val =
        header 3 5 (-14+i.val) := by decide +kernel
    exact a ⟨i,p⟩
  have u : 0x6c000 < 2^i := Nat.lt_of_lt_of_le (by decide : 0x6c000<2^19)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow u,above _ _ _ (by omega)]

private theorem launch {t w : Nat} (ok : agree 14 (evolve 0x6c000 t) w=true) :
    Has (frame (header 3 5) t) (-14) 14 w := by
  have h := ((header_bits (14+2*t)).after (m:=14) t (Nat.le_refl _)).replace
    (Nat.le_refl _) ok
  intro i hi
  rw [h i hi,frame]
  congr 1
  omega

set_option maxRecDepth 10000 in
private theorem near : Has (exampleSource.phase (2^3)) (-14) 14 3 :=
  launch (t:=1088) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem far : Has (exampleSource.phase (2^4)) (-14) 14 1 :=
  launch (t:=2176) (by decide +kernel)

private theorem found (k : Nat) (j : Int) (a : j<0)
    (b : exampleSource.phase (2^k) j = true)
    (c : ∀ i, j<i → i<0 → exampleSource.phase (2^k) i=false) :
    exampleSource.ray k=j := by
  let e := exampleSource
  have s : e.site=0 := rfl
  have h := e.armed k 1
  have f := e.value k 1
  rw [Nat.mul_one] at h f
  have q : e.phase (2^k) (e.ray k)=true := f
  by_cases t : j<e.ray k
  · have l := (e.bounds k).1
    have u := c _ t (by unfold Train.ray;omega)
    exact False.elim (Bool.false_ne_true (u.symm.trans q))
  by_cases d : e.ray k<j
  · have u := (h j d).trans (e.start.2 _ (by omega))
    exact False.elim (Bool.false_ne_true (u.symm.trans b))
  change e.ray k=j
  omega

theorem ray3 : exampleSource.ray 3= -13 := by
  refine found 3 _ (by decide) (near 1 (by decide)).symm ?_
  intro i lo hi
  have a := near (i+14).toNat (by omega)
  have b : ∀ j : Fin 14, 1<j.val → (3:Nat).testBit j.val=false := by decide +kernel
  rw [b ⟨(i+14).toNat,by omega⟩ (by change 1<(i+14).toNat;omega),show -14+↑(i+14).toNat=i by omega] at a
  exact a.symm

theorem ray4 : exampleSource.ray 4= -14 := by
  refine found 4 _ (by decide) (far 0 (by decide)).symm ?_
  intro i lo hi
  have a := far (i+14).toNat (by omega)
  have b : ∀ j : Fin 14, 0<j.val → (1:Nat).testBit j.val=false := by decide +kernel
  rw [b ⟨(i+14).toNat,by omega⟩ (by change 0<(i+14).toNat;omega),show -14+↑(i+14).toNat=i by omega] at a
  exact a.symm

theorem example_bias : bias exampleSource 3=true := by
  rw [bias,ray4]
  exact (near 0 (by decide)).symm

variable {x : Row}

theorem tap_pair (h : exampleSource.Armed 3 x) :
    let y := frame x 1088
    exampleSource.Armed 3 y ∧
    y (-13) = (!x (-13)) ∧ y (-14) = (x (-14) ^^ !x (-13)) := by
  have w := (adjacent h (by rw [ray3,ray4];decide)).step
  have a := w.2.1
  have b := w.2.2
  rw [ray3] at a
  rw [ray3,ray4,example_bias] at b
  refine ⟨h.back,a,b.trans ?_⟩
  cases x (-14) <;> cases x (-13) <;> rfl

private theorem deeper (h : exampleSource.Armed 3 x) (q : x (-13)=false) :
    exampleSource.Armed 4 x := by
  intro i hi
  rw [ray4] at hi
  by_cases u : i= -13
  · rw [u,q]
    exact (exampleSource.start.2 _ (by decide)).symm
  exact h _ (by rw [ray3];omega)

theorem consume (h : exampleSource.Armed 3 x) (q : x (-13)=false) :
    let y := frame x 1088
    let z := frame y 1088
    y (-14)=(!x (-14)) ∧ z (-14)=y (-14) ∧
    frame z 1 (-15)=(z (-15) ^^ y (-14)) := by
  have a := tap_pair h
  have b := tap_pair a.1
  have c := a.2.1
  have d := b.2.1
  have y := b.2.2
  rw [q] at c
  rw [c] at d y
  have f := gate exampleSource (k:=4) (by decide) (deeper b.1 d)
  rw [ray4,y] at f
  exact ⟨by rw [a.2.2,q,Bool.not_false,Bool.xor_true],by simpa using y,by simpa using f⟩

private theorem timings (e : Train) (s : e.site=0)
    (a : e.ray 3= -13) (b : e.ray 4= -14) :
    e.duration 3=7 ∧ e.duration 4=7 := by
  rw [Train.ray,s] at a b
  unfold Train.duration
  omega

private theorem delays :
    exampleSource.duration 3=7 ∧ exampleSource.duration 4=7 :=
  timings exampleSource rfl ray3 ray4

/-- One site at the completed direction write selects the following
lap update. Lower cells are allowed to change during the wait. -/
theorem select_again (h : exampleSource.Armed 3 x) (v : Bool) :
    let y := put (frame x 7) (-13) v
    let z := frame y 1081
    z (-13)=v ∧ frame z 1088 (-14)=(z (-14) ^^ !v) := by
  let y := put (frame x 7) (-13) v
  let z := frame y 1081
  have p : ∀ i>exampleSource.ray 3, y i=frame x (exampleSource.duration 3) i := by
    intro i hi
    rw [ray3] at hi
    rw [delays.1,show y=put (frame x 7) (-13) v from rfl,put,if_neg (by omega)]
  have g := h.transfer p
  dsimp only at g
  rw [delays.1] at g
  have a : exampleSource.Armed 3 z := g.1
  have q := a.read.symm.trans g.2
  rw [ray3] at q
  have b : z (-13)=v := q.trans (by simp [y,put])
  exact ⟨b,by rw [(tap_pair a).2.2,b]⟩

/-- One site at the completed lap write governs the subsequent XOR
into the next arbitrary bit. -/
theorem use_again (h : exampleSource.Armed 3 x) (q : x (-13)=false) (v : Bool) :
    let y := put (frame x 7) (-14) v
    let z := frame y 2169
    z (-14)=v ∧ frame z 1 (-15)=(z (-15) ^^ v) := by
  let y := put (frame x 7) (-14) v
  let z := frame y 2169
  have p : ∀ i>exampleSource.ray 4, y i=frame x (exampleSource.duration 4) i := by
    intro i hi
    rw [ray4] at hi
    rw [delays.2,show y=put (frame x 7) (-14) v from rfl,put,if_neg (by omega)]
  have g := (deeper h q).transfer p
  dsimp only at g
  rw [delays.2] at g
  have a : exampleSource.Armed 4 z := g.1
  have r := a.read.symm.trans g.2
  rw [ray4] at r
  have b : z (-14)=v := r.trans (by simp [y,put])
  have t := gate exampleSource (k:=4) (by decide) a
  rw [ray4,b] at t
  exact ⟨b,t⟩

end Rule30.HeadSplit
