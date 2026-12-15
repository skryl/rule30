import Rule30.CompassBellApertureSevenSoundPortSpan

/-! The first missing high at site zero is visible directly in one column.
Three consecutive readings suffice. With just two taps the minimum
separation for detection on the first broken tick is nine. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Vertical
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry

variable {x : Row} {t k d : Nat}

/-- The tests have no phase input. Their dates refer to their last sample. -/
def three (x : Row) (t : Nat) :=
  2≤t ∧ run x (t-2) 0=false ∧ run x (t-1) 0=false ∧ run x t 0=false

def two (x : Row) (t : Nat) :=
  9≤t ∧ run x (t-9) 0=false ∧ run x t 0=false

def first (p : Nat → Prop) (t : Nat) := p t ∧ ∀i<t,¬p i

private theorem stock (t : Nat) :
    ¬(Canal.clock t=false ∧ Canal.clock (t+1)=false ∧ Canal.clock (t+2)=false) ∧
    ¬(Canal.clock t=false ∧ Canal.clock (t+9)=false) := by
  have e : ∀i : Fin 13,
      ¬(Canal.clock i.val=false ∧ Canal.clock (i.val+1)=false ∧ Canal.clock (i.val+2)=false) ∧
      ¬(Canal.clock i.val=false ∧ Canal.clock (i.val+9)=false) := by decide +kernel
  have v := e ⟨t%13,by omega⟩
  simp only [Canal.clock,Nat.mod_mod,show (t%13+1)%13=(t+1)%13 by omega,
    show (t%13+2)%13=(t+2)%13 by omega,show (t%13+9)%13=(t+9)%13 by omega] at *
  exact v

theorem protectedPrefix (u : ∀i≤t,face (run x i)=beat i) :
    ¬three x t ∧ ¬two x t := by
  constructor
  · rintro ⟨l,a,b,c⟩
    rw [reading (u _ (by omega))] at a b c
    have v := (stock (t-2)).1
    rw [show t-2+1=t-1 by omega,show t-2+2=t by omega] at v
    exact v ⟨a,b,c⟩
  rintro ⟨l,a,b⟩
  rw [reading (u _ (by omega))] at a b
  have v := (stock (t-9)).2
  rw [show t-9+9=t by omega] at v
  exact v ⟨a,b⟩

theorem quietColumn (h : Rings x) (t : Nat) : ¬three x t ∧ ¬two x t :=
  protectedPrefix (fun i _ => h i)

theorem missing (h : Break x t) (e : t%13=12) :
    first (three x) t ∧ first (two x) t := by
  have l := h.delay
  have z : run x t 0=false := congrArg (fun a => a.2.2.2) h.actual
  have a : ∀i<t,¬three x i ∧ ¬two x i :=
    fun i v => protectedPrefix (fun j p => h.before j (by omega))
  refine ⟨⟨⟨by omega,?_,?_,z⟩,fun i v => (a i v).1⟩,⟨⟨by omega,?_,z⟩,fun i v => (a i v).2⟩⟩
  · rw [reading (h.before _ (by omega)),Canal.clock,show (t-2)%13=10 by omega];rfl
  · rw [reading (h.before _ (by omega)),Canal.clock,show (t-1)%13=11 by omega];rfl
  · rw [reading (h.before _ (by omega)),Canal.clock,show (t-9)%13=3 by omega];rfl

theorem everyDate (k : Nat) :
    first (three (atDate k)) (25+13*k) ∧ first (two (atDate k)) (25+13*k) :=
  missing (unlimited k).2.2.2.2 (by omega)

theorem verdict (h : Armed x) :
    ((∃t,three x t) ↔ alarmBit.eventually x) ∧
    ((∃t,two x t) ↔ alarmBit.eventually x) := by
  rw [(characterize h).1]
  by_cases b : ∃n,sample x n=false
  · obtain ⟨n,r,s⟩ := earliest x b
    have u := missing (departure h r s).2 (by unfold test;omega)
    exact ⟨iff_of_true ⟨_,u.1.1⟩ b,iff_of_true ⟨_,u.2.1⟩ b⟩
  have z : Rings x := (characterize h).2.2.mpr fun n =>
    by cases a : sample x n with
    | true => rfl
    | false => exact False.elim (b ⟨n,a⟩)
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (quietColumn z t).1 g) b,
         iff_of_false (fun ⟨t,g⟩ => (quietColumn z t).2 g) b⟩

/-- For every shorter gap the very pair at the break has already
occurred earlier on this same run. This includes the one-bit test. -/
theorem earlierPair (h : Break x t) (l : 25≤t) (e : t%13=12) (s : d<9) :
    ∃j,j+d<t ∧ run x j 0=run x (t-d) 0 ∧ run x (j+d) 0=run x t 0 := by
  have z : run x t 0=false := congrArg (fun a => a.2.2.2) h.actual
  by_cases a : d=0
  · subst d
    have f : run x 0 0=false := reading (h.before _ (by omega))
    exact ⟨0,by omega,f.trans z.symm,f.trans z.symm⟩
  let prior : Fin 9 → Fin 13 := fun u =>
    ([0,10,3,2,1,6,4,3,2] : List (Fin 13)).get u
  have p : ∀u : Fin 9,u.val≠0 →
      Canal.clock (prior u).val=Canal.clock (12-u.val) ∧
      Canal.clock ((prior u).val+u.val)=false := by unfold prior;decide +kernel
  let j := prior ⟨d,s⟩
  obtain ⟨c,b⟩ := p ⟨d,s⟩ a
  change Canal.clock j.val=Canal.clock (12-d) at c
  have v := j.isLt
  refine ⟨j.val,by omega,?_,?_⟩
  · rw [reading (h.before _ (by omega)),reading (h.before _ (by omega)),c]
    rw [Canal.clock,Canal.clock,show (t-d)%13=(12-d)%13 by omega]
  rw [reading (h.before _ (by omega)),z]
  exact b

theorem optimal (h : Armed x) (s : d<9) (p : Bool → Bool → Prop)
    (m : first (fun u => d≤u ∧ p (run x (u-d) 0) (run x u 0)) t) :
    ¬ first (three x) t := by
  intro g
  obtain ⟨n,r,a⟩ := earliest x ((characterize h).1.mp ((verdict h).1.mp ⟨_,g.1⟩))
  have v := (departure h r a).2
  have y := (missing v (by unfold test;omega)).1
  have E : t=test n+8 := by
    by_cases w : t<test n+8
    · exact False.elim (y.2 _ w g.1)
    by_cases w' : test n+8<t
    · exact False.elim (g.2 _ w' y.1)
    omega
  subst t
  obtain ⟨j,l,u,z⟩ := earlierPair v (by unfold test;omega) (by unfold test;omega) s
  apply m.2 _ l
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel,u,z]
  exact m.1.2

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Vertical
