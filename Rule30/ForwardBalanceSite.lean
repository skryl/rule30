import Rule30.ForwardBalanceTable

/-!
An active place has a repeated driving prefix, an inverted first bit,
and no period doubling at the second bit. All assumptions apply to
the reference row. Later proofs permit arbitrary records.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through flipSite)

structure Place where
  f : Nat
  d : Nat
  period : Nat
  deriving DecidableEq, Repr

def Place.tap (s : Place) := s.f-29
def Place.path (s : Place) : Link := ⟨s.f,s.d⟩
def Place.flight (s : Place) := s.path.flight
def Place.code (s : Place) := s.path.code

structure Arm (x : Tape) (s : Place) (q : Bool) : Prop where
  space : 29≤s.f
  range : s.f+12802≤s.d
  empty : Blank x s.f (s.d+1)
  header : ∃ w, Leading x s.f w ∧ Warm w q

structure Circuit (x : Tape) (s : Place) : Prop where
  arm : Arm x s true
  even : 2*(s.period/2)=s.period
  time : s.flight+1540<s.period
  returns : Through (steps x s.period) x s.d
  invert : steps x s.period (s.d+1)=(!x (s.d+1))
  spare : Through (steps x (s.period+s.period)) x (s.d+2)

def Place.map (s : Place) (x : Tape) := action (steps x s.flight) s.d (s.period/2)

def Place.mode (s : Place) (x : Tape) := (s.map x).mode

def Place.dates (s : Place) (x : Tape) := schedule s.code (s.mode x).index

def Place.carry (s : Place) (x : Tape) := (s.mode x).twice

def Place.load (s : Place) (x : Tape) := s.flight+(s.dates x).load
def Place.write (s : Place) (x : Tape) := s.flight+(s.dates x).write
def Place.test (s : Place) (x : Tape) := s.flight+(s.dates x).test
def Place.finish (s : Place) (x : Tape) := s.flight+(s.dates x).finish

variable {x z : Tape} {s : Place} {q : Bool}

theorem Arm.command (h : Arm x s q) : x s.tap=q := by
  obtain ⟨w,b,v⟩ := h.header
  exact (b.bit _ (by decide : 29<depth) h.space).trans v.1

theorem Arm.copy (h : Arm x s q) (a : Through z x s.d) : Arm z s q := by
  have := h.range
  obtain ⟨w,b,v⟩ := h.header
  refine ⟨h.space,h.range,?_,w,b.copy (a.short (by omega)),v⟩
  intro i e f
  rw [a _ (by omega)]
  exact h.empty i e f

theorem Arm.changed (h : Arm x s q) :
    Arm (flipSite x s.tap) s (!q) ∧ Beyond (flipSite x s.tap) x s.f := by
  have b : Beyond (flipSite x s.tap) x s.f := by
    intro i p
    rw [flipSite,if_neg (by unfold Place.tap;omega)]
  obtain ⟨w,l,v⟩ := h.header
  refine ⟨⟨h.space,h.range,?_,_,l.flip h.space,ForwardReach.changed v⟩,b⟩
  intro i p e
  rw [b i p,h.empty i p e]

theorem Arm.arrival (h : Arm x s q) :
    6400≤s.flight ∧ s.f+2*s.flight<s.d ∧
    s.d-(s.f+2*s.flight)=2-s.code.val/16 ∧ s.flight%16=s.code.val%16 := by
  have := h.range
  dsimp only [Place.flight,Place.code,Place.path,Link.code,Link.flight]
  rcases (show (s.d-s.f)%2=0 ∨ (s.d-s.f)%2=1 by omega) with v|v <;> rw [v] <;> omega

theorem Arm.cone (h : Arm x s q) :
    Cone (steps x s.flight) s.d (ForwardCarry.driver s.code q) 4260 := by
  obtain ⟨a,b,c,d⟩ := h.arrival
  obtain ⟨w,l,v⟩ := h.header
  have r := h.empty.carry l s.flight (by omega)
  rw [settled v.2.1 _ a,show wave (delay q+s.flight)=wave (delay q+s.code.val%16) by
      unfold wave;exact congrArg (flow origin) (by omega)] at r
  have := h.range
  intro i hi
  rw [ForwardCarry.driver,Nat.testBit_shiftLeft]
  by_cases k : i≥2-s.code.val/16
  · rw [decide_eq_true k,Bool.true_and,←r.bit _ (by unfold depth;omega) (by omega)]
    congr 1
    omega
  rw [decide_eq_false k,Bool.false_and]
  exact h.empty.time _ _ (by omega) (by omega)

theorem Arm.entry (h : Arm x s q) (t : Nat) (l : t≤1539) :
    read (steps x (s.flight+t)) s.d=
      ForwardBalance.entry s.code q (cells (steps x s.flight) s.d).index t := by
  have := h.range
  rw [steps_add,read,h.cone.observe (by omega) (by omega) _ (by omega)]
  rfl

theorem Arm.no_early (h : Arm x s q) :
    cells (steps (flipSite x s.tap) s.flight) s.d=cells (steps x s.flight) s.d := by
  have b := h.changed.2
  have := h.arrival.2.1
  rw [cells,cells,b.time _ (s.d+1) (by omega),b.time _ (s.d+2) (by omega),
    b.time _ (s.d+3) (by omega),b.time _ (s.d+4) (by omega)]

theorem Circuit.shift (h : Circuit x s) (t : Nat) :
    ForwardCarry.Difference (steps (steps x t) s.period) (steps x t) ⟨s.d⟩ := by
  have a : ForwardCarry.Difference (steps x s.period) x ⟨s.d⟩ := ⟨h.returns,h.invert⟩
  rw [←steps_add,Nat.add_comm,steps_add]
  exact a.time t

theorem Circuit.shift_twice (h : Circuit x s) (t : Nat) :
    Through (steps (steps (steps x t) s.period) s.period) (steps x t) (s.d+2) := by
  rw [←steps_add,←steps_add,Nat.add_comm t,steps_add]
  exact h.spare.time t

theorem Circuit.map (h : Circuit x s) (a : Through z (steps x s.flight) s.d) :
    read (steps z s.period) s.d=(s.map x).apply (read z s.d) := by
  have := h.arm.range
  have e := acted (by omega) a (s.period/2)
  rw [h.even] at e
  exact e

theorem Circuit.reduced (h : Circuit x s) (a : Through z (steps x s.flight) s.d) :
    read (steps z s.period) s.d=(s.mode x).apply (read z s.d) := by
  let w := steps x s.flight
  have p := h.shift s.flight
  have raw : read (steps w s.period) s.d=(s.map x).apply (read w s.d) :=
    h.map (fun _ _ => rfl)
  have early : ((s.map x).apply (read w s.d)).a=(!(read w s.d).a) := by
    rw [←raw]
    exact p.bit
  have later : ((s.map x).apply ((s.map x).apply (read w s.d))).b=(read w s.d).b := by
    rw [←raw]
    have v : read (steps (steps w s.period) s.period) s.d=
        (s.map x).apply (read (steps w s.period) s.d) := h.map p.before
    rw [←v]
    exact h.shift_twice s.flight _ (Nat.le_refl _)
  rw [h.map a]
  exact (s.map x).reduced _ early later _

theorem Place.bounds (s : Place) (x : Tape) :
    (s.dates x).load<(s.dates x).write ∧ (s.dates x).write<(s.dates x).test ∧
    (s.dates x).test<(s.dates x).finish ∧ (s.dates x).finish≤1539 := by
  obtain ⟨a,b,c,d,_⟩ := verified s.code (s.mode x).index
  exact ⟨a,b,c,d⟩

theorem Circuit.order (h : Circuit x s) :
    s.load x<s.write x ∧ s.write x<s.test x ∧ s.test x<s.finish x ∧
    s.finish x<s.period := by
  have := s.bounds x
  have := h.time
  unfold Place.load Place.write Place.test Place.finish
  omega

end Rule30.ForwardBalance
