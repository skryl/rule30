import Rule30.ForwardBalanceForm

/-!
A finite compiler giving each selected station any desired initial
triple. Adding another station preserves every earlier raw trajectory.
The resulting finite row is itself a valid source of further stations.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through Edge)

def Place.prepare (s : Place) (x : Tape) (v : Triple) :=
  realize x s.d (s.load x) (v.withLast false)

structure Prepared (x z : Tape) (s : Place) (v : Triple) : Prop where
  earlier : Through z x s.d
  input : s.input x z=v

def Context.slot (c : Context) := c.place 0

def Context.size (c : Context) := c.slot.d+4263

def Context.write (c : Context) (v : Triple) : Tape := fun i =>
  if i≤c.slot.d+3 then c.slot.prepare c.x v i else
  if i≤c.size then (ForwardReach.signal true).testBit (c.size-i) else false

def Context.next (c : Context) (v : Triple) : Context := ⟨c.write v,c.size⟩

def compile (y : Bool) (p : Nat → Triple) : Nat → Context
  | 0 => origin y
  | n+1 => (compile y p n).next (p n)

variable {x z w : Tape} {v : Triple} {s : Place} {c : Context}
  {y : Bool} {p : Nat → Triple} {i n : Nat}

theorem same (h : Through x z (s.d+3)) : read x s.d=read z s.d := by
  unfold read take cells
  rw [h (s.d+1) (by omega),h (s.d+2) (by omega),h (s.d+3) (by omega)]

theorem prepared (x : Tape) (s : Place) (v : Triple) :
    Prepared x (s.prepare x v) s v := by
  constructor
  · intro j h
    rw [Place.prepare,realize,if_neg (by omega)]
  · rw [Place.input,read,Place.prepare,realized]
    rfl

theorem Prepared.copy (h : Prepared x z s v) (e : Through w z (s.d+3)) :
    Prepared x w s v := by
  refine ⟨fun j b => (e _ (by omega)).trans (h.earlier j b),?_⟩
  rw [Place.input,same (s:=s) (e.time _)]
  exact h.input

theorem Prepared.future (h : Prepared x z s v) (e : Circuit x s) (k : Nat) :
    s.measure x z k=v.advance (s.carry x) k := by
  rw [e.future h.earlier,h.input]

theorem Context.prepared (c : Context) (v : Triple) :
    Prepared c.x (c.next v).x c.slot v := by
  apply (ForwardBalance.prepared c.x c.slot v).copy
  intro i h
  change c.write v i=_
  rw [write,if_pos h]

theorem Context.ready_next (c : Context) (v : Triple) : Ready (c.next v) := by
  let w := ForwardReach.signal true
  have upper (i : Nat) (a : i<depth) : c.write v (c.size-i)=w.testBit i := by
    unfold depth at a
    have e : c.slot.d+3<c.size-i := by unfold Context.size;omega
    rw [Context.write,if_neg (by omega),if_pos (by omega),show c.size-(c.size-i)=i by
      unfold Context.size;omega]
  have l : Leading (c.write v) c.size w := by
    intro i a
    rw [behind,if_pos (by unfold depth at a;unfold Context.size;omega),upper _ a]
  have e : Edge (c.write v) c.size := by
    constructor
    · exact (l.bit 0 (by decide) (by omega)).trans (show w.testBit 0=true by
        unfold w;decide +kernel)
    intro i b
    rw [Context.write,if_neg (by unfold Context.size at b;omega),if_neg (by omega)]
  refine ⟨e,⟨?_,_,l,signal_warm true⟩⟩
  change 29≤c.slot.d+4263
  omega

theorem Ready.bigger (h : Ready c) : c.f+12802≤c.slot.d := by
  exact (h.place 0).2.1

theorem Ready.keep (h : Ready c) (v : Triple) :
    Through (c.next v).x c.x c.f :=
  (c.prepared v).earlier.short (by have := h.bigger;omega)

theorem compiled (y : Bool) (p : Nat → Triple) (n : Nat) : Ready (compile y p n) := by
  cases n with
  | zero => exact initial y
  | succ n => exact (compile y p n).ready_next _

theorem extent (y : Bool) (p : Nat → Triple) (e : i≤n) :
    (compile y p i).f≤(compile y p n).f := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    let c := compile y p j
    have h : c.f+12802≤c.slot.d := (compiled _ _ _).bigger
    change (compile y p i).f≤c.f at ih
    change _≤c.slot.d+4263
    omega

theorem archive (y : Bool) (p : Nat → Triple) (e : i≤n) :
    Through (compile y p n).x (compile y p i).x (compile y p i).f := by
  induction e with
  | refl => exact fun _ _ => rfl
  | @step j h ih =>
    intro k a
    have b := Nat.le_trans a (extent y p h)
    exact ((compiled y p j).keep (p j) _ b).trans (ih k a)

theorem bank (y : Bool) (p : Nat → Triple) (e : i<n) :
    let c := compile y p i
    Circuit c.x c.slot ∧ Prepared c.x (compile y p n).x c.slot (p i) := by
  let c := compile y p i
  have h := compiled y p i
  refine ⟨(h.place 0).1,(c.prepared (p i)).copy ?_⟩
  apply (archive y p (show i+1≤n from e)).short
  change c.slot.d+3≤c.slot.d+4263
  omega

theorem disjoint (y : Bool) (p : Nat → Triple) (e : i<n) :
    (compile y p i).slot.d+4200<(compile y p n).slot.tap := by
  let c := compile y p i
  let d := compile y p n
  have r : c.slot.d+4263≤d.f := extent y p (show i+1≤n from e)
  have h : d.slot.f=d.f := ((compiled y p n).place 0).2.2
  change c.slot.d+4200<d.slot.f-29
  omega

end Rule30.ForwardBalance
