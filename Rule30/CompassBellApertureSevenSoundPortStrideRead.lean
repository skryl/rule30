import Rule30.CompassBellApertureSevenSoundPortStrideField

/-! All remaining symbols, phase, head and write enable on one row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

def config (p : Bool) (k : Nat) (a : Bool) :=
  if p then half k a else whole k a

structure Correct (x : Row) (b : Int) (c : CTS.Config program) : Prop where
  phasePin : odd x b=decide (c.phase.val=1)
  emptyPin : empty x b=c.tape.isEmpty
  headPin : c.tape≠[] → c.tape.head?=some (head x b)
  output : (if writes x b then [true,true] else []) =
    (if c.tape.headD false then program.rules c.phase else [])
  all : Reads x b c.tape

variable {x : Row} {b : Int} {p a : Bool} {k : Nat}

theorem Pins.here (h : Pins x b p true a) : wordHere x b=(config p 0 a).tape := by
  have f := h.e
  rw [empty,h.o] at f
  rw [wordHere,h.o,h.h,h.u]
  cases p <;> cases a <;> simp at f ⊢
  all_goals first | rfl | rw [f];rfl

theorem Frame.reads (h : Frame x b p k a) :
    Reads x b (config p k a).tape := by
  have z := h.endpt.pins
  refine ⟨rail k a,fun i l=>(h.before l).s,z.s,?_⟩
  cases k with
  | zero =>
    have l : rail 0 a=0 := by cases a <;> rfl
    rw [expand,l,if_pos rfl]
    exact h.center.here
  | succ k =>
    have l : rail (k+1) a≠0 := by cases a <;> simp [rail] <;> omega
    have r : (if a then rail (k+1) a else rail (k+1) a/2)=k+1 := by
      cases a <;> simp [rail]
    have g : (stay x (b+lane (rail (k+1) a)) && !empty x (b+lane (rail (k+1) a)))=a := by
      rw [z.r,z.e]
      cases p <;> cases a <;> rfl
    rw [expand,if_neg l]
    unfold lane at g
    simp only [g,r,h.lead.o]
    cases p <;> rfl

theorem Frame.correct (h : Frame x b p k a) : Correct x b (config p k a) := by
  have g := h.reads
  cases k with
  | zero =>
    have q := h.center
    refine ⟨?_,?_,?_,?_,g⟩
    · rw [q.o];cases p <;> rfl
    · rw [q.e];cases p <;> cases a <;> rfl
    · rw [q.h];cases p <;> cases a
      · exact fun z=>False.elim (z rfl)
      all_goals exact fun _=>rfl
    · rw [writes,q.o,q.h];cases p <;> cases a <;> rfl
  | succ k =>
    have q := h.lead
    refine ⟨?_,?_,?_,?_,g⟩
    · rw [q.o];cases p <;> rfl
    · rw [q.e];cases p <;> simp only [config,whole,half,CTS.initial]
      all_goals first | rw [first];rfl | rw [left];rfl
    · rw [q.h];cases p <;> simp only [config,whole,half,CTS.initial]
      all_goals first | rw [first];exact fun _=>rfl | rw [left];exact fun _=>rfl
    · rw [writes,q.o,q.h]
      cases p <;> simp only [config,whole,half,CTS.initial]
      all_goals first | rw [first];rfl | rw [left];rfl

theorem Correct.halted {c : CTS.Config program} (h : Correct x b c) :
    empty x b=true ↔ CTS.halted c := by
  rw [h.emptyPin,List.isEmpty_iff,CTS.halted]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
