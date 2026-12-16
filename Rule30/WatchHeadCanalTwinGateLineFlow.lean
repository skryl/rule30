import Rule30.WatchHeadCanalTwinGateLineCheck

/-! A probe only flips the cell at its stated coordinate.
There is no intervention on the ordinary path. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Packet
open Meter.Thirteen.Two (Data)
set_option Elab.async false

def shot (x : Row) (a : Mode) : Row := fun i =>
  let y := run x (tick a)
  if a.isSome ∧ i=site a then !y i else y i

def path (x : Row) (a : Mode) (t : Nat) :=
  if t<tick a then run x t else run (shot x a) (t-tick a)

theorem ordinary (x : Row) : path x none=run x := by
  have e : shot x none=run x (tick none) := by funext i; simp [shot]
  funext i
  rw [path,e]
  split
  · rfl
  rw [←run_add,show tick none+(i-tick none)=i by omega]

theorem after (x : Row) (a : Mode) (i : Nat) : path x a (tick a+i)=run (shot x a) i := by
  rw [path,if_neg (by omega),Nat.add_sub_cancel_left]

variable {x : Row} {p : Data} {a : Mode}

theorem Ordered.prior (h : Ordered x p) (a : Mode) :
    trace (run x 17) (-41) 5 (delay a) ∧
      Has (run x (tick a)) (-40) (564-delay a) (prior p a) := by
  have g := limits p a
  rw [tick,run_add]
  exact Cascade.scanned h.handoff.1 (fun i l => h.handoff.2 i (by omega)) (measured p a)

theorem Ordered.mark (h : Ordered x p) (q : Probe) :
    run x (tick (some q)) (site (some q))=label p q := by
  have l := limits p (some q)
  exact ((h.prior (some q)).2 (offset (some q)) (by omega)).symm.trans (marks p q)

theorem Ordered.switch (h : Ordered x p) (a : Mode) :
    Lower (shot x a) (-41) (5+delay a) ∧ Has (shot x a) (-40) (564-delay a) (switched p a) := by
  obtain ⟨r,g⟩ := h.prior a
  refine ⟨?_,?_⟩
  · intro i
    simp only [shot,if_neg (show ¬(a.isSome=true ∧ (-41:Int)-↑i=site a) by unfold site;omega),
      tick,run_add]
    exact r.2 i
  intro i l
  rw [switched,shot,←g i l]
  split
  · rename_i e
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases r : i=offset a
    · subst i; simp [site,e]
    simp [site,e,Ne.symm r,r, show (↑i:Int)≠↑(offset a) by omega]
  rename_i e; simp [e]

theorem Ordered.phase (h : Ordered x p) (a : Mode)
    (e : sends p a=true ∨ a.isSome=true) :
    trace (shot x a) (-41) (5+delay a) (boundary p a-delay a) ∧
    Has (run (shot x a) (boundary p a-delay a)) (-40) 16 (finalWord p a) := by
  have l := limits p a
  have r : boundary p a≤548 := by rw [boundary];split <;> omega
  have s := h.switch a
  exact Cascade.scanned s.1 (fun i u => s.2 i (by omega)) (checked p a e).1

theorem Ordered.send (h : Ordered x p) (e : sends p a=true) :
    trace (shot x a) (-41) (5+delay a) (release p a-delay a) ∧
    Pulse (run (shot x a) (release p a-delay a)) (-41) := by
  obtain ⟨r,q⟩ := h.phase a (Or.inl e)
  rw [boundary,if_pos e] at r q
  have l := limits p a
  exact ⟨r,r.2.phase (by omega),q.replace (by decide) ((checked p a (Or.inl e)).2.1 e)⟩

theorem Ordered.mute (h : Ordered x p) (e : sends p a=false) : Off (shot x a) (-41) := by
  cases a with
  | none =>
    have b : (ports p).2=false := by simpa [sends] using e
    have z : Start (run x 17) ((ports p).1,false) := by rw [←b];exact h.1.start
    have r : shot x none=run x 17 := by funext i;simp [shot,tick,delay]
    rw [r]
    intro j t
    have g : Lower (run (run x 17) t) 0 (4+t) := by
      induction t with
      | zero => exact z.1
      | succ k ih =>
        rw [←Nat.add_assoc]
        exact ih.next (z.silent k).2
    rw [show (-41:Int)-41*↑j=0-41*↑(j+1:Nat) by omega]
    exact g.far j
  | some q =>
    have f : (some q).isSome=true := rfl
    obtain ⟨r,l⟩ := h.phase (some q) (Or.inr f)
    have b := limits p (some q)
    have s : boundary p (some q)=548 := by rw [boundary,e];rfl
    rw [s] at r l
    apply r.off
    apply Locked.forever (t:=5+548)
    refine ⟨r.2.phase (by omega),_,(checked p (some q) (Or.inr f)).2.2 e,?_⟩
    intro i u
    change (_%2^11 : Nat).testBit i=_
    rw [Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
    exact l i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
