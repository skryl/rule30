import Rule30.NandFuseDates

/-!
An arbitrary vector of three-bit replacements at one instant, with
an optional second vector of replacements on the following sweep.
The same modified orbit supplies all later visits to both outputs.
-/
namespace Rule30.NandFuse.Array
open Pulse BlockReturn Packet

def address (d : Int) (i : Nat) := left (slot i)+d

def scatter (s : Row) (d : Int) (f : Nat → Three) : Nat → Row
  | 0 => plant s (address d 0) (f 0)
  | k+1 => plant (scatter s d f k) (address d (k+1)) (f (k+1))

variable {d a : Int} {s r : Row} {i n : Nat} {x y z : Bool}

private theorem lower (lt : n < i) (a : Int) (hi : a ≤ address d i+10)
    (f : Nat → Three) : scatter s d f n a = s a := by
  have h : a < address d n := by
    have := spacing lt
    unfold address at *
    omega
  induction n with
  | zero => rw [scatter,untouched _ _ _ _ (by omega) (by omega) (by omega)]
  | succ n ih =>
    rw [scatter,untouched _ _ _ _ (by omega) (by omega) (by omega)]
    exact ih (by omega) (by have := spacing (by omega : n<n+1);unfold address at *;omega)

theorem close (hi : i ≤ n) (a : Int) (lo : address d i ≤ a) (up : a ≤ address d i+10)
    (f : Nat → Three) :
    scatter s d f n a = plant s (address d i) (f i) a := by
  induction n with
  | zero => rw [show i=0 by omega,scatter]
  | succ n ih =>
    by_cases eq : i=n+1
    · subst i
      simp only [scatter,plant,Forward.put,lower (Nat.lt_succ_self n) a up]
    have h : address d (n+1)+4<a := by
      have := spacing (by omega : i<n+1)
      unfold address at *
      omega
    rw [scatter,untouched _ _ _ _ (by omega) (by omega) (by omega)]
    exact ih (by omega)

theorem bounded (hs : Blank s (3:Nat)) (hd : d ≤ 0) (f : Nat → Three) (n : Nat) :
    Blank (scatter s d f n) (3:Nat) := by
  have far (k : Nat) : address d k+4<3 := by unfold address left;omega
  induction n with
  | zero =>
    intro i hi
    have := far 0
    rw [scatter,untouched _ _ _ _ (by omega) (by omega) (by omega),hs _ hi]
  | succ n ih =>
    intro i hi
    have := far (n+1)
    rw [scatter,untouched _ _ _ _ (by omega) (by omega) (by omega),ih _ hi]

/-- This local property does not constrain the three editable bits. -/
def Frame (s : Row) (a : Int) (x y : Bool) : Prop :=
  ∀ v : Three, view (cell (plant s a v) 2) a = update v ∧
    mode (cell (plant s a v) 2) a = enable x y v

theorem of_window (h : Has s a 11 (context x y z)) : Frame s a x y :=
  first_change h

theorem ordinary (h : Frame s a x y) :
    view (cell s 2) a = update (view s a) ∧
    mode (cell s 2) a = enable x y (view s a) ∧
    cell s 4 a = second (enable x y (view s a)) (update (view s a)) := by
  have t := h (view s a)
  rw [same] at t
  exact ⟨t.1,t.2,by rw [show (4:Nat)=2+2 by decide,Writeback.step_rows,two_ticks,t.1,t.2]⟩

theorem written_at (hi : i ≤ n) (f : Nat → Three) :
    view (scatter s d f n) (address d i) = f i := by
  have e := written s (address d i) (f i)
  rw [← e]
  unfold view
  rw [close hi _ (by omega) (by omega),close hi _ (by omega) (by omega),
    close hi _ (by omega) (by omega)]

theorem bits_at (hi : i ≤ n) (f : Nat → Three)
    (h : Frame s (address d i) x y) :
    let u := cell (scatter s d f n) 2
    view u (address d i) = update (f i) ∧ mode u (address d i) = enable x y (f i) := by
  let b := address d i
  have e (k : Int) (lo : b ≤ k) (up : k ≤ b+4) :
      cell (scatter s d f n) 2 k = cell (plant s b (f i)) 2 k := by
    apply light_cone
    intro j jl ju
    exact close hi _ (by unfold b at lo;omega) (by unfold b at up;omega) _
  have g := h (f i)
  dsimp only
  unfold view mode
  rw [e _ (by unfold b;omega) (by unfold b;omega),
    e _ (by unfold b;omega) (by unfold b;omega), e _ (by unfold b;omega) (by unfold b;omega),
    e _ (by unfold b;omega) (by unfold b;omega), e _ (by unfold b;omega) (by unfold b;omega)]
  exact g

theorem retained (hs : Blank s (3:Nat)) (hd : -11 ≤ d)
    (hi : i ≤ n) (phase t : Nat) :
    let a := address d i
    let u := cell s (phase*span n+t)
    view u a = view (cell s t) a ∧ mode u a = mode (cell s t) a ∧ u a = cell s t a := by
  have e := repeat_cells hs hi t phase
  dsimp only
  unfold view mode address
  rw [e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega)]
  exact ⟨rfl,rfl,rfl⟩

/-- The input vector is overwritten once. All later visits give the
changed first result, the enable it computes, and the second result. -/
theorem joint (hs : Blank s (3:Nat)) (lo : -11 ≤ d) (up : d ≤ 0) (hi : i ≤ n)
    (h : Frame s (address d i) x y) (v : Nat → Three) (phase : Nat) :
    let u := scatter s d v n
    let a := address d i
    let t := phase*span n
    view u a = v i ∧ view (cell u t) a = v i ∧
    view (cell u (t+2)) a = update (v i) ∧
    mode (cell u (t+2)) a = enable x y (v i) ∧
    cell u (t+4) a = second (enable x y (v i)) (update (v i)) := by
  intro u a t
  have b := bounded hs up v n
  have w : view u a = v i := written_at hi v
  have q := retained b lo hi phase 0
  have g := retained b lo hi phase 2
  have e := bits_at hi v h
  have k : view (cell u (t+2)) a = update (v i) := g.1.trans e.1
  have m : mode (cell u (t+2)) a = enable x y (v i) := g.2.1.trans e.2
  refine ⟨w,?_,k,m,?_⟩
  · exact (show view (cell u t) a = view u a by simpa [view] using q.1).trans w
  rw [show t+4=t+2+2 by omega,Writeback.step_rows,two_ticks,m,k]

/-- Do a second simultaneous intervention, this time on the second
gate's data and controls. Its enable was computed from the first. -/
theorem independent (hs : Blank s (3:Nat)) (lo : -11 ≤ d) (up : d ≤ 0) (hi : i ≤ n)
    (h : Frame s (address d i) x y) (v w : Nat → Three) (phase later : Nat) :
    let a := address d i
    let u := cell (scatter s d v n) (phase*span n+2)
    let z := scatter u d w n
    view u a = update (v i) ∧ mode u a = enable x y (v i) ∧
    view z a = w i ∧ cell z (later*span n+2) a = second (enable x y (v i)) (w i) := by
  intro a u z
  obtain ⟨_,_,g,e,_⟩ := joint hs lo up hi h v phase
  have b : Blank z (3:Nat) := bounded (Pulse.front (bounded hs up v n) _) up w n
  have m : mode z a = mode u a := by
    unfold z mode a
    rw [close hi _ (by omega) (by omega),close hi _ (by omega) (by omega),
      untouched _ _ _ _ (by omega) (by omega) (by omega),
      untouched _ _ _ _ (by omega) (by omega) (by omega)]
  have q : view z a = w i := written_at hi w
  have k := (retained b lo hi later 2).2.2
  exact ⟨g,e,q,k.trans (by rw [two_ticks,m,e,q])⟩

end Rule30.NandFuse.Array
