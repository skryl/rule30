import Rule30.GridRevisitVisitCount

/-!
The western register has no wraparound. Each extra pulse advances the last live cell by 24 rays. Conjugating by the finite seed makes this evolution an odometer in the existing arithmetic library.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def End (s : Tape) (n : Nat) := s n=true ∧ ∀i,n<i → s i=false

variable {x : Tape} {n i j a : Nat} {q : Phase4} {b : Bool}

theorem End.next (h : End x n) (c : Carry) : End (fill c x) (n+2) := by
  constructor
  · rw [fill,push,h.1,h.2 _ (by omega)]
    simp
  intro i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
  rw [Nat.add_comm,fill,push,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem End.apply (h : End x n) (w : Trace) :
    End (fillTrace w x) (n+2*w.length) := by
  induction w with
  | nil => simpa [fillTrace] using h
  | cons c w ih =>
    rw [List.length_cons,show n+2*(w.length+1)=n+2*w.length+2 by omega]
    exact ih.next c

theorem finite (q : Phase4) (b : Bool) : End (seed q b) 5 := by
  constructor
  · rfl
  intro i l
  rw [seed,Rec.concat,if_neg (by omega)]
  exact beq_eq_false_iff_ne.mpr (by omega)

theorem edge (q : Phase4) (b : Bool) (a : Nat) :
    End (side q b a) (5+24*a) := by
  have w : (stack a).length=12*a := train_size a
  rw [show 5+24*a=5+2*(stack a).length by omega]
  exact (finite q b).apply _

theorem same (q : Phase4) (b : Bool) (a j : Nat)
    (e : side q b a=side q b j) : a=j := by
  have p := edge q b a
  rw [e] at p
  have u := edge q b j
  rcases Nat.lt_trichotomy a j with h|h|h
  · exact Bool.noConfusion ((p.2 _ (by omega)).symm.trans u.1)
  · exact h
  exact Bool.noConfusion ((u.2 _ (by omega)).symm.trans p.1)

theorem law (w : Trace) : Unitriangular (fillTrace w) := by
  induction w with
  | nil => intro x y i e;rfl
  | cons c w ih =>
    have e : fill c=Arithmetic.act (c.bit,c.opened) := by
      funext x i
      match i with
      | 0 => cases c <;> rfl
      | 1 | _+2 => rfl
    exact ih.comp (show Unitriangular (fill c) by rw [e];apply Arithmetic.control)

def mix (q : Phase4) (b : Bool) : Transform := fun y i => seed q b i ^^ y i

theorem undo (q : Phase4) (b : Bool) (y : Tape) : mix q b (mix q b y)=y := by
  funext i
  simp [mix]

theorem linear (q : Phase4) (b : Bool) : Unitriangular (mix q b) := by
  intro x y i _
  unfold mix
  cases seed q b i <;> cases x i <;> cases y i <;> rfl

def lap (q : Phase4) (b : Bool) : Transform :=
  fun y => mix q b (fillTrace history (mix q b y))

theorem laps (q : Phase4) (b : Bool) (a : Nat) :
    Arithmetic.iterate (lap q b) a Odometer.blank=mix q b (side q b a) := by
  induction a with
  | zero => funext i;change false=(seed q b i ^^ seed q b i);simp
  | succ a ih =>
    change lap q b (Arithmetic.iterate (lap q b) a Odometer.blank)=_
    rw [ih,lap,undo]
    rw [side,side,show stack (a+1)=history++stack a from rfl,fill_append]

def clock (q : Phase4) (b : Bool) : Odometer.Clock where
  step := lap q b
  lawful := ((linear q b).comp (law history)).comp (linear q b)
  bound := fun d => 5+24*2^d
  live := by
    intro d
    have u := Nat.two_pow_pos d
    rw [laps,mix,(finite q b).2 _ (by omega),(edge q b (2^d)).1]
    rfl

end Rule30.Grid.Revisit.Visit
