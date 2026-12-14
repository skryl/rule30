import Rule30.ForwardBalanceSite

/-!
Match a finite table to any physical row with the same driving prefix.
The short operation computes the complete next load, including the
persistent third record. Separate comparisons isolate the two writes.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through flipSite earlier)

def Place.atContact (s : Place) (z : Tape) := cells (steps z s.flight) s.d

def Place.input (s : Place) (x z : Tape) := read (steps z (s.load x)) s.d

def Place.written (s : Place) (x z : Tape) := read (steps z (s.write x)) s.d

def Place.result (s : Place) (x z : Tape) := read (steps z (s.test x)) s.d

def Place.done (s : Place) (x z : Tape) := read (steps z (s.finish x)) s.d

variable {x z : Tape} {s : Place}

theorem Place.check (s : Place) (x : Tape) (j : Fin 16) :
    let t := s.dates x
    let a := entry s.code true j t.load
    let b := entry s.code true j t.write
    let c := entry s.code true j t.test
    let d := entry s.code true j t.finish
    let u := entry s.code false j t.load
    let v := entry s.code false j t.write
    b=a.write ∧ c=b.gate ∧ d=a.balance (s.carry x) ∧
    u.a=a.a ∧ u.b=a.b ∧ v.a=a.a ∧ v.b=(!a.b) ∧
    ∀ w : Bool, entry s.code true (((s.mode x).apply (take (bits j.val))).withLast w).index
      t.load=d := by
  have h := (verified s.code (s.mode x).index).2.2.2.2 j
  simp only [Mode.decode] at h
  exact h

theorem Circuit.refresh (h : Circuit x s) (a : Through z x s.d) :
    Through (steps z s.period) x s.d :=
  fun i b => (a.time _ i b).trans (h.returns _ b)

theorem Circuit.operation (h : Circuit x s) (a : Through z x s.d) :
    s.written x z=(s.input x z).write ∧
    s.result x z=(s.written x z).gate ∧
    s.done x z=(s.input x z).balance (s.carry x) := by
  have arm := h.arm.copy a
  have := s.bounds x
  have v := s.check x (s.atContact z).index
  unfold Place.input Place.written Place.result Place.done
    Place.load Place.write Place.test Place.finish
  rw [arm.entry _ (by omega),arm.entry _ (by omega),arm.entry _ (by omega),
    arm.entry _ (by omega)]
  exact ⟨v.1,v.2.1,v.2.2.1⟩

theorem Circuit.contact (h : Circuit x s) (a : Through z x s.d) :
    take (s.atContact (steps z s.period))=(s.mode x).apply (take (s.atContact z)) := by
  unfold Place.atContact
  rw [←steps_add,Nat.add_comm,steps_add]
  exact h.reduced (a.time _)

theorem restore (v : Cells) : (take v).withLast v.d=v := rfl

theorem Circuit.reloaded (h : Circuit x s) (a : Through z x s.d) :
    s.input x (steps z s.period)=s.done x z := by
  have arm := h.arm.copy a
  have arm' := h.arm.copy (h.refresh a)
  have := s.bounds x
  have e := (s.check x (s.atContact z).index).2.2.2.2.2.2.2
    (s.atContact (steps z s.period)).d
  rw [decode,←h.contact a,restore] at e
  unfold Place.input Place.done Place.load Place.finish
  rw [arm'.entry _ (by omega),arm.entry _ (by omega)]
  exact e

theorem Circuit.next (h : Circuit x s) (a : Through z x s.d) :
    s.input x (steps z s.period)=(s.input x z).balance (s.carry x) := by
  rw [h.reloaded a,(h.operation a).2.2]

theorem Circuit.command (h : Circuit x s) (a : Through z x s.d) :
    let u := s.input x (flipSite z s.tap)
    let v := s.written x (flipSite z s.tap)
    let w := s.input x z
    u.a=w.a ∧ u.b=w.b ∧ v.a=w.a ∧ v.b=(!w.b) := by
  have arm := h.arm.copy a
  have alt := arm.changed.1
  have := s.bounds x
  have e := (s.check x (s.atContact z).index).2.2.2
  dsimp only [Place.input,Place.written,Place.load,Place.write]
  rw [alt.entry _ (by omega),alt.entry _ (by omega),arm.entry _ (by omega),
    arm.no_early]
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩

/-- Pull an arbitrary physical substitution back to the start of the
period. This argument concerns only the proof of independence. -/
theorem lift {w : Tape} {t : Nat} (a : Through z x s.d)
    (b : Through w (steps z t) s.d) : Through (passes w t) x s.d := by
  have c : Through (passes w t) z s.d := by
    apply backward (t:=t)
    rw [cancel]
    exact b
  exact fun i u => (c _ u).trans (a i u)

theorem Circuit.tested (h : Circuit x s) {w : Tape}
    (a : Through w (steps x (s.write x)) s.d) :
    read (steps w (s.test x-s.write x)) s.d=(read w s.d).gate := by
  have v := (h.operation (lift (s:=s) (fun _ _ => rfl) a)).2.1
  have := h.order
  unfold Place.result Place.written at v
  rw [show s.test x=s.write x+(s.test x-s.write x) by omega,steps_add,cancel] at v
  exact v

/-- The next physical cell reads the newly computed C when B is low. -/
theorem output (z : Tape) (d : Nat) :
    push z (d+4)=(z (d+4) ^^ ((read z d).c || (read z d).b)) := rfl

theorem Circuit.decision (h : Circuit x s) (a : Through z x s.d) :
    let v := s.input x z
    let p := steps z (s.test x)
    let q := flipSite p (s.d+3)
    push p (s.d+4)=(p (s.d+4) ^^ (v.b || (v.c ^^ ((!v.a) && !v.b)))) ∧
    push q (s.d+4)=(push p (s.d+4) ^^ !v.b) := by
  have v := h.operation a
  let p := steps z (s.test x)
  have bit : read p s.d=(s.input x z).write.gate := v.2.1.trans (congrArg Triple.gate v.1)
  have one : (read (flipSite p (s.d+3)) s.d).c=(!(read p s.d).c) := by
    simp [read,take,cells,flipSite]
  have two : (read (flipSite p (s.d+3)) s.d).b=(read p s.d).b := by
    simp [read,take,cells,flipSite]
  have keep : flipSite p (s.d+3) (s.d+4)=p (s.d+4) := by simp [flipSite]
  change push p _=_ ∧ push (flipSite p (s.d+3)) _=_
  rw [output,output,one,two,keep,bit]
  refine ⟨?_,?_⟩
  · rw [Bool.or_comm]
    rfl
  exact (show ∀ a b c : Bool,
    (a ^^ ((!b) || c))=(a ^^ (b || c) ^^ !c) by decide) _ _ _

end Rule30.ForwardBalance
