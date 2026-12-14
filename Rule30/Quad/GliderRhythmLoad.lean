import Rule30.Quad.GliderRhythmCross

/-! Build a prepared stage by inversion at two cuts. Neither the
incoming decision nor its calculated successor enters the encoder. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler
open Courier (Below rewind pull)

def width (w : List Bool) := 2786+2524*w.length
def next (j : Int) (w : List Bool) := j-↑(width w)
def duration (w : List Bool) := 1+service w

def bus : List Bool → Int → Bool
  | [],i => (join 1 1548 channel 7).testBit i.toNat
  | b::w,i => if i<2524 then (Delay.tile b 37).testBit i.toNat else bus w (i-2524)

def dummy (j : Int) (w : List Bool) : Row := fun i =>
  if i<j+1236 then (tile 37).testBit (i-j).toNat else bus w (i-(j+1236))

def pin (j : Int) : Row := fun i => decide (i=j-2)

def prep (j : Int) (w : List Bool) (y : Row) :=
  let k := next j w
  pull (pin j) (rewind (dummy k w) y k (service w)) (j-2)

variable {x y z : Row} {j : Int} {w : List Bool} {q : Bool}

theorem offset (j : Int) (w : List Bool) : edge (next j w) w+1548=j-2 := by
  unfold edge next width
  omega

private theorem install (g : ∀ i≥j,x i=bus w (i-j)) :
    Stored x j 37 w ∧ Has x (j+2524*↑w.length) 1548 channel ∧
    Key x (j+2524*↑w.length+1548) false := by
  induction w generalizing j with
  | nil =>
    rw [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    have e : Has x j (1548+4) (join 1 1548 channel 7) := by
      intro i _
      rw [g _ (by omega),bus,show (j+↑i-j).toNat=i by omega]
    exact ⟨True.intro,e.split.1,.inl e.split.2⟩
  | cons b w ih =>
    rw [List.length_cons,show j+2524*↑(w.length+1:Nat)=j+2524+2524*↑w.length by omega]
    have s : ∀ i≥j+2524,x i=bus w (i-(j+2524)) := by
      intro i hi
      rw [g _ (by omega),bus,if_neg (by omega),show i-j-2524=i-(j+2524) by omega]
    obtain ⟨h,a,b⟩ := ih s
    refine ⟨⟨?_,h⟩,a,b⟩
    intro i hi
    rw [g _ (by omega),bus,if_pos (by omega),show (j+↑i-j).toNat=i by omega]

theorem setup (j : Int) (w : List Bool) (y : Row) :
    let x := rewind (dummy j w) y j (service w)
    Working x j w ∧ Key x (edge j w+1548) false := by
  let x := rewind (dummy j w) y j (service w)
  have g : ∀ i≥j+1236,x i=bus w (i-(j+1236)) := by
    intro i hi
    rw [show x=rewind (dummy j w) y j (service w) by rfl,
      Courier.rewind_high _ _ _ _ _ (by omega),dummy,if_neg (by omega)]
  obtain ⟨s,a,k⟩ := install g
  refine ⟨⟨⟨?_,s⟩,a⟩,k⟩
  intro i hi
  rw [Courier.rewind_high _ _ _ _ _ (by omega),dummy,if_pos (by omega),
    show (j+↑i-j).toNat=i by omega]

theorem reserved (h : Below x (prep j w y) j) : Has x (j-2) 2 1 := by
  intro i hi
  rw [h _ (by omega),prep,Courier.pull_high _ _ _ _ (by omega),pin]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · simp
  simp [show j-2+1≠j-2 by omega]
  decide

theorem entered (h : Below x (prep j w y) j) :
    Below (frame x 1) (rewind (dummy (next j w) w) y (next j w) (service w)) (j-2) := by
  intro i hi
  exact (h.tick i hi).trans (Courier.pull_low _ _ _ _ hi)

theorem Stored.same (h : Stored x j 37 w) (g : Below y x (j+2524*↑w.length)) :
    Stored y j 37 w := by
  induction w generalizing j with
  | nil => trivial
  | cons b l ih =>
    rw [List.length_cons,show j+2524*↑(l.length+1:Nat)=j+2524+2524*↑l.length by omega] at g
    rw [Stored] at h
    refine ⟨?_,ih h.2 g⟩
    intro i hi
    rw [g _ (by omega)]
    exact h.1 i hi

theorem Working.same (h : Working x j w) (g : Below y x (edge j w+1548)) :
    Working y j w := by
  refine ⟨⟨?_,h.1.2.same (g.mono (by unfold edge;omega))⟩,?_⟩
  · intro i hi
    rw [g _ (by unfold edge;omega)]
    exact h.1.1 i hi
  intro i hi
  rw [g _ (by omega)]
  exact h.2 i hi

theorem parallel {p t : Nat} (h : Quiet x j p t) (g : Quiet y j p t) (a : Below x y j) :
    Below (frame x t) (frame y t) j := by
  induction t with
  | zero => rwa [origin,origin]
  | succ t ih =>
    have z := ih (fun i hi => h i (by omega)) (fun i hi => g i (by omega))
    have eq (i : Nat) (hi : i<2) := (h t (by omega) i hi).symm.trans (g t (by omega) i hi)
    rw [add,add]
    simpa only [show j+1+1-2=j by omega] using ((z.next (by simpa using eq 0 (by decide))).next (eq 1 (by decide))).tick

end Rule30.Quad.Glider.Rhythm
