import Rule30.ForwardCarryPulse

/-!
The subroutine is rearmed indefinitely. Its primary output returns
as the next input. The inactive member of the primary pair remains
unchanged during the whole two-stage operation. A new selector
controls the second pair at every return.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through flipSite earlier)

/-- Earlier rays agree at the stated phase. The four records are free. -/
def On (y : Bool) (i t : Nat) (x : Tape) :=
  Through x (steps (seed y) t) (station y i).d

variable {x z : Tape} {y : Bool} {i k t : Nat}

theorem On.copy (h : On y i t x) (a : Through z x (station y i).d) : On y i t z :=
  fun _ b => (a _ b).trans (h _ b)

theorem On.tick (h : On y i t x) (v : Nat) : On y i (t+v) (steps x v) := by
  unfold On at *
  rw [steps_add]
  exact h.time v

theorem On.cycle (h : On y i t x) : Difference (steps x (period i)) x (station y i) := by
  have a := antiperiod y i t
  rw [steps_add] at a
  unfold On at h
  have b := h.time (period i)
  refine ⟨fun j p => ((b j p).trans (a.before j p)).trans (h j p).symm,?_⟩
  let g := station y i
  by_cases e : x g.site=steps (seed y) t g.site
  · have u : Through x (steps (seed y) t) g.site := by
      intro j p
      by_cases w : j=g.site
      · rw [w,e]
      unfold Gate.site at p w
      exact h j (by change j≤g.d;omega)
    exact ((u.time (period i) _ (Nat.le_refl _)).trans a.bit).trans (congrArg (!·) e.symm)
  have d : Difference x (steps (seed y) t) g :=
    ⟨h,(show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ e⟩
  change steps x (period i) g.site=(!x g.site)
  rw [(d.time (period i)).bit,d.bit]
  exact congrArg (!·) a.bit

theorem On.again (h : On y i t x) : On y i t (steps x (period i)) :=
  h.copy h.cycle.before

theorem On.repeat (h : On y i t x) (k : Nat) : On y i t (rowAt x i k) := by
  induction k with
  | zero => rw [rowAt,Nat.mul_zero,steps];exact h
  | succ k ih => rw [advance];exact ih.again

theorem On.active (h : On y i 0 x) : Launch x (station y i) y true :=
  ⟨by have := (location y i).2.1;omega,h⟩

theorem On.relay (h : On y i (station y i).write x) :
    let g := station y i
    g.read (steps x (g.use-g.write))=g.plan.act (g.read x) :=
  (On.active (x:=seed y) (i:=i) (y:=y) (fun _ _ => rfl)).continue h

theorem On.trigger (h : On y i (station y i).write x) (k : Nat) :
    let g := station y i
    let z := rowAt x i k
    let w := steps z (g.use-g.write)
    g.output w=(g.output z).toggle (z g.site) ∧
    primary (g.read w)=primary (g.read z) := by
  have r := (h.repeat k).relay
  dsimp only at r ⊢
  rw [Gate.output,r,Schedule.act_secondary]
  exact ⟨rfl,rfl⟩

theorem compared (x : Tape) (y : Bool) (i k : Nat) :
    let g := station y i
    rowAt (flipSite x g.site) i k g.site=(!rowAt x i k g.site) := by
  let g := station y i
  have d : Difference (flipSite x g.site) x g := by
    exact ⟨earlier _ (by unfold Gate.site;omega),by simp [flipSite]⟩
  exact (d.time _).bit

theorem On.edited (h : On y i (station y i).write x) (k : Nat) :
    let g := station y i
    let z := rowAt (flipSite x g.site) i k
    g.output (steps z (g.use-g.write))=
      (g.output z).toggle (!rowAt x i k g.site) := by
  have a := h.copy (earlier x (show (station y i).d<(station y i).site by
    unfold Gate.site;omega))
  have e := (a.trigger k).1
  dsimp only at e ⊢
  rw [e,compared]

theorem On.kept (h : On y i 0 x) (k : Nat) :
    let g := station y i
    let z := rowAt x i k
    let next := rowAt x i (k+1)
    let input := g.read (steps z g.load)
    let written := g.read (steps z g.write)
    let done := g.read (steps z g.use)
    let later := g.read (steps next g.load)
    written.a=(!input.a) ∧ written.b=input.b ∧
    done.a=written.a ∧ done.b=input.b ∧ later.a=written.a := by
  have a := (h.repeat k).active
  have b := (h.repeat (k+1)).active
  obtain ⟨p,q⟩ := a.written
  dsimp only
  rw [a.relay,a.first,b.first,advance,(h.repeat k).cycle.bit]
  exact ⟨p,q,rfl,q,p.symm⟩

theorem On.next_choice (h : On y i 0 x) (k : Nat) :
    let g := station y i
    let z := rowAt x i k
    let next := rowAt x i (k+1)
    let written := g.read (steps z g.write)
    let later := steps next g.write
    g.output (steps next g.use)=(g.output later).toggle (!written.a) := by
  have a := (h.repeat (k+1)).active
  have b := (h.repeat k).active
  dsimp only
  rw [Gate.output,a.relay,Schedule.act_secondary,a.written.1,b.written.1,advance,
    (h.repeat k).cycle.bit]
  rfl

theorem reference (y : Bool) (i t : Nat) : On y i t (steps (seed y) t) :=
  fun _ _ => rfl

/-- One visit on the original finite seed, without an edit. -/
theorem operation (y : Bool) (i k : Nat) :
    let g := station y i
    let z := rowAt (seed y) i k
    let a := g.read (steps z g.load)
    let b := g.read (steps z g.write)
    let c := g.read (steps z g.use)
    a.a=decide (k%2=1) ∧ b.a=(!a.a) ∧ b.b=a.b ∧
    c.a=b.a ∧ c.b=b.b ∧ g.plan.secondary c=(g.plan.secondary b).toggle b.a := by
  have h := launch y i k
  dsimp only
  rw [h.first,h.relay,Schedule.act_secondary]
  exact ⟨odd y i k,h.written.1,h.written.2,rfl,rfl,rfl⟩

end Rule30.ForwardCarry
