import Rule30.LampCourierPlain
import Rule30.LampCourierData

/-!
One ordinary input bit and three generations of remote writes.
The same fixed detectors work for both inputs and for all eight
joint diagnostic settings of the three writes. The four reads below
have explicit dates. They are not a stopping test at unknown time.
-/
namespace Rule30.Quick.LampCourier
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

/-- Observe the gate, both copies of the output and the interval
to the next physical NAND instruction, all on the same row history. -/
structure Control (u : Row) (t : Nat) (v : Bool) : Prop where
  alarm : Quick.alarm.fires (run u t) ↔ v=false
  both : run u (t+1) 1=v ∧ run u (t+1) 2=v
  early : Pace.clocked.fires (run u (t+2)) ↔ v=true
  late : v=false → Pace.clocked.fires (run u (t+10))

private theorem fromSocket {u : Row} {t : Nat} {a : Bool}
    (p : LampHop.Command (run u t) 1 (!a)) : Control u (t+14) a := by
  have out := p.actual.iff (show (!a)=true ↔ a=false by simp)
  have z := out.alarm
  have k := out.register
  have x := out.early
  have y := out.delay
  rw [←run_add,←run_add] at z k x y
  refine ⟨z,?_,x.trans (by cases a <;> simp),y⟩
  have r : run u (t+14+1) 1=a := by
    have l : run u (t+14+1) 1=false ↔ a=false := k.2
    cases e : run u (t+14+1) 1 <;> cases a <;> simp_all
  exact ⟨r,k.1.symm.trans r⟩

variable (a b c d : Bool)

theorem controlOne : Control (initial a) 15 a := fromSocket (source a)

theorem controlTwo : Control (one a b) 202 b := fromSocket (receiver a b)

private theorem controller {u : Row} {t : Nat}
    (p : Pace.Computes (run u t) ∧ Pace.answer (run u t)=c) : Control u (t+6) c := by
  obtain ⟨⟨_,_,g,l,r,w⟩,e⟩ := p
  rw [e,←run_add] at g l r
  simp only [e,←run_add] at w
  refine ⟨?_,⟨l,r⟩,?_,?_⟩
  · cases c
    · exact iff_of_true g rfl
    exact iff_of_false (fun q => Bool.noConfusion
      (((gate_iff false _).mp q).2.2.symm.trans ((gate_iff true _).mp g).2.2))
      (by decide)
  · have p := w 8 (by decide) (by cases c <;> decide)
    exact p.trans (by cases c <;> decide)
  intro h
  rw [h] at w
  exact (w 16 (by decide) (by decide)).mpr rfl

theorem controlThree : Control (two a b c) 2664 c := controller c (operation a b c)

/-- The three stationary sites at the final sample return 111 exactly
for a high remote bit. This equivalence holds under *every* earlier
choice of input, first write and second write. -/
theorem report :
    sum.fires (run (three a b c d) 31926) ↔ d=true := by
  obtain ⟨h,p⟩ := finish a b c d
  rw [p,sum_iff,h.partial 6 (by decide),left _ _ (by decide),center,edge]
  change true=true ∧ true=true ∧ finalBit a b c d=true ↔ d=true
  simp only [complete,true_and]

/-- Joint intervention table. The history always continues from the
previous diagnostic copy, without restoring any of the other cells. -/
theorem table :
    Control (initial a) 15 a ∧ run (initial a) 21 25=(!a) ∧
    Control (one a b) 202 b ∧ run (one a b) 514 331=(!b) ∧
    Control (two a b c) 2664 c ∧ run (two a b c) 7177 4514=(!c) ∧
    (sum.fires (run (three a b c d) 31926) ↔ d=true) :=
  ⟨controlOne a,(first a).2,controlTwo a b,second a b,
    controlThree a b c,third a b c,report a b c d⟩

/-- The entire unedited experiment, stated without any substitution. -/
theorem natural :
    let u := initial a
    LampHop.Command (run u 1) 1 (!a) ∧ Control u 15 a ∧ run u 21 25=(!a) ∧
    LampHop.Command (run u 209) 1 a ∧ Control u 223 (!a) ∧ run u 535 331=a ∧
    Pace.Computes (run u 3193) ∧ Pace.answer (run u 3193)=a ∧
    Control u 3199 a ∧ run u 7712 4514=(!a) ∧ (sum.fires (run u 39638) ↔ a=false) := by
  have r := receiver a (!a)
  rw [cleanOne,←run_add,Bool.not_not] at r
  have op := operation a (!a) a
  rw [cleanTwo,←run_add] at op
  have p := controlTwo a (!a)
  have q := controlThree a (!a) a
  have s := report a (!a) a (!a)
  rw [cleanOne] at p
  rw [cleanTwo] at q
  rw [cleanThree,←run_add,Bool.not_eq_true'] at s
  obtain ⟨_,w,_,x,_,y⟩ := changes a
  have shift {t n : Nat} {v : Bool} (p : Control (run (initial a) n) t v) :
      Control (initial a) (n+t) v := by
    obtain ⟨j,k,l,m⟩ := p
    simp only [←run_add,←Nat.add_assoc] at j k l m
    exact ⟨j,k,l,m⟩
  exact ⟨source a,controlOne a,w,r,shift p,x,op.1,op.2,shift q,y,s⟩


/-- Turn a diagnostic switch on to flip just this row and site. The
off setting is the identity on the entire row. -/
def choose (u : Row) (j : Int) (s : Bool) :=
  if s then LampLoop.alter j u else u

private theorem choice {u : Row} {j : Int} {v : Bool} (e : u j=v) (s : Bool) :
    choose u j s=LampHop.set u j (v ^^ s) := by
  rw [←e]
  cases s
  · simp [choose,LampHop.keep]
  rw [choose,LampHop.different _ _ _ (by cases u j <;> decide)]
  rfl

/-- No direct setting is needed to test the dependence. From either
initial row, independently toggling any *one* remote write reverses
the last detector. Toggling any two cancels at that detector. -/
theorem switches (r s t : Bool) :
    let x := choose (run (initial a) 21) 25 r
    let y := choose (run x 514) 331 s
    let z := choose (run y 7177) 4514 t
    Control x 202 ((!a) ^^ r) ∧ Control y 2664 (a ^^ r ^^ s) ∧
      (sum.fires (run z 31926) ↔ ((!a) ^^ r ^^ s ^^ t)=true) := by
  let b := (!a) ^^ r
  let c := a ^^ r ^^ s
  let d := (!a) ^^ r ^^ s ^^ t
  have x : choose (run (initial a) 21) 25 r=one a b := choice (first a).2 r
  have y : choose (run (one a b) 514) 331 s=two a b c := by
    rw [choice (second a b) s,show (!b)=(a ^^ r) by
      unfold b
      cases a <;> cases r <;> decide]
    rfl
  have z : choose (run (two a b c) 7177) 4514 t=three a b c d := by
    rw [choice (third a b c) t,show (!c)=((!a) ^^ r ^^ s) by
      unfold c
      cases a <;> cases r <;> cases s <;> decide]
    rfl
  dsimp only
  rw [x,y,z]
  exact ⟨controlTwo a b,controlThree a b c,report a b c d⟩

/-- Even the diagnostic copies resume a clock with indefinitely
recurring changed commands of both polarities. This assertion does
not extend the three remote flights to an infinite sequence. -/
theorem continues (v : Bool) (n : Nat) :
    ∃ j, n≤j ∧ j<n+8*LampMiss.wait v+12 ∧
      LampMiss.Edge (run (three a b c d) 8) j v := by
  obtain ⟨h,r⟩ := thirdJoin a b c d
  rw [r]
  exact LampMiss.window h v n

end Rule30.Quick.LampCourier
