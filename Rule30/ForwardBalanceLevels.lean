import Rule30.ForwardBalanceRun

/-!
There is always a free program bit at one of two successive levels.
Indeed the first three free bits at an even return have order at
most four. This prevents two successive gaps of length one.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through)

theorem Affine.four (u : Affine) (v : Triple) :
    u.apply (u.apply (u.apply (u.apply v)))=v := by
  have e : ∀ x y z p q r a b c : Bool,
      let f : Affine := ⟨x,y,z,p,q,r⟩
      let w : Triple := ⟨a,b,c⟩
      f.apply (f.apply (f.apply (f.apply w)))=w := by
    decide +kernel
  exact e _ _ _ _ _ _ _ _ _

structure Candidate (x : Tape) (s : Place) : Prop where
  arm : Arm x s true
  even : 2*(s.period/2)=s.period
  time : s.flight+1540<s.period
  returns : Through (steps x s.period) x s.d
  invert : steps x s.period (s.d+1)=(!x (s.d+1))

def choose (s u : Place) := if s.d+2≤u.d then s else u

variable {x : Tape} {s u : Place} {y : Bool} {i : Nat}

theorem Candidate.four (h : Candidate x s) :
    Through (steps x ((s.period+s.period)+(s.period+s.period))) x (s.d+3) := by
  let z := steps x s.period
  let w := steps z s.period
  let v := steps w s.period
  have a : Through z x s.d := h.returns
  have b : Through w x s.d := fun j l => (a.time _ j l).trans (a j l)
  have c : Through v x s.d := fun j l => (b.time _ j l).trans (a j l)
  have d : Through (steps v s.period) x s.d := fun j l => (c.time _ j l).trans (a j l)
  have r (t : Tape) (e : Through t x s.d) :
      read (steps t s.period) s.d=(action x s.d (s.period/2)).apply (read t s.d) := by
    have q := acted (by have := h.arm.range;omega) e (s.period/2)
    rw [h.even] at q
    exact q
  have p : read (steps v s.period) s.d=read x s.d := by
    rw [r _ c]
    unfold v
    rw [r _ b]
    unfold w
    rw [r _ a]
    unfold z
    rw [r _ (fun _ _ => rfl),Affine.four]
  rw [←Nat.add_assoc,steps_add,steps_add,steps_add]
  intro j l
  by_cases h₀ : j≤s.d
  · exact d j h₀
  rcases (show j=s.d+1 ∨ j=s.d+2 ∨ j=s.d+3 by omega) with k|k|k <;> subst j
  · exact congrArg Triple.a p
  · exact congrArg Triple.b p
  · exact congrArg Triple.c p

theorem Candidate.grow (a : Candidate x s) (b : Candidate x u)
    (p : u.period=s.period+s.period) : s.d<u.d := by
  have z : Through (steps x u.period) x (s.d+1) := by
    have h : ForwardCarry.Difference (steps x s.period) x ⟨s.d⟩ :=
      ⟨a.returns,a.invert⟩
    have r := h.time s.period
    rw [p,steps_add]
    intro j e
    by_cases f : j=s.d+1
    · subst j
      have t := r.bit
      change steps (steps x s.period) s.period (s.d+1)=(!(steps x s.period (s.d+1))) at t
      rw [t,a.invert,Bool.not_not]
    exact ((a.returns.time s.period) _ (by omega)).trans (a.returns j (by omega))
  by_cases w : u.d+1≤s.d+1
  · have bad := (z _ w).symm.trans b.invert
    exact False.elim ((show ∀ v : Bool, v≠(!v) by decide) _ bad)
  omega

theorem Candidate.pick (a : Candidate x s) (b : Candidate x u)
    (p : u.period=s.period+s.period) : Circuit x (choose s u) ∧ s.d≤(choose s u).d := by
  have g := a.grow b p
  rw [choose]
  split
  · refine ⟨⟨a.arm,a.even,a.time,a.returns,a.invert,?_⟩,Nat.le_refl _⟩
    rw [←p]
    exact b.returns.short (by omega)
  refine ⟨⟨b.arm,b.even,b.time,b.returns,b.invert,?_⟩,by omega⟩
  rw [p]
  exact a.four.short (by omega)

def level (y : Bool) (i : Nat) : Place :=
  ⟨37,(ForwardCarry.station y i).d,ForwardCarry.period i⟩

def station (y : Bool) (i : Nat) := choose (level y i) (level y (i+1))

theorem level_ok (y : Bool) (i : Nat) :
    Candidate (ForwardCarry.seed y) (level y i) := by
  have h := ForwardCarry.initial y i
  have a := (ForwardCarry.location y i).2.1
  have v := ForwardCarry.long i
  have b := (ForwardCarry.fresh y i).2.1
  unfold ForwardCarry.width at b
  refine ⟨⟨show 29≤37 by decide,?_,?_,_,program_leads y true,launch_warm y true⟩,
    ?_,?_,h.before,h.bit⟩
  · change 37+12802≤(ForwardCarry.station y i).d
    omega
  · intro j t _
    exact (program_edge y true).after _ t
  · change 2*(ForwardCarry.period i/2)=ForwardCarry.period i
    have := ForwardCarry.multiple16 i
    omega
  · change (ForwardCarry.first y i-1-37-1)/2+1540<ForwardCarry.period i
    omega

/-- One 38-bit row, with a persistent program bit available arbitrarily far out. -/
theorem levels (y : Bool) (i : Nat) :
    Circuit (ForwardCarry.seed y) (station y i) ∧ i+12839≤(station y i).d := by
  obtain ⟨a,b⟩ := (level_ok y i).pick (level_ok y (i+1)) (ForwardCarry.double i)
  exact ⟨a,Nat.le_trans (ForwardCarry.location y i).2.1 b⟩

theorem Circuit.two_trips (h : Circuit x s) :
    steps x (s.period+s.period) (s.d+3)=(x (s.d+3) ^^ s.carry x) := by
  let w := steps x s.flight
  have z : Through (steps w s.period) w s.d := (h.shift _).before
  have q : read (steps (steps w s.period) s.period) s.d=
      (s.mode x).apply ((s.mode x).apply (read w s.d)) := by
    rw [h.reduced z]
    exact congrArg _ (h.reduced (z:=w) (fun _ _ => rfl))
  rw [Mode.double] at q
  have v : steps (steps w s.period) s.period (s.d+3)=(w (s.d+3) ^^ s.carry x) :=
    congrArg Triple.c q
  unfold w at v
  rw [←steps_add,←steps_add,Nat.add_comm s.flight,steps_add] at v
  have r := ForwardCarry.difference_xor (g:=⟨s.d+2⟩) h.spare s.flight
  change steps (steps x (s.period+s.period)) s.flight (s.d+3)=
    (steps x (s.period+s.period) (s.d+3) ^^ (x (s.d+3) ^^ steps x s.flight (s.d+3))) at r
  exact (show ∀ a b c d : Bool,(a ^^ d)=(b ^^ (c ^^ a)) → b=(c ^^ d) by decide)
    _ _ _ _ (v.symm.trans r)

end Rule30.ForwardBalance
