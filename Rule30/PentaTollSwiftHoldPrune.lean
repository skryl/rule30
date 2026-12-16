import Rule30.PentaTollSwiftHoldReach

/-! A periodic controller that ignores every group outside the
forward closure of the sixteen possible starting symbols. At
a western tap both incoming phases are considered possible. -/
namespace Rule30.Penta.Toll.Swift.Hold.Prune
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def may (m : Kind) (i : Nat) :=
  (m.bits (false,true))[i]? == some true || (m.bits (true,true))[i]? == some true

theorem emitted {p : Program} {x : Row} (e : Fits x p) (k : Nat) (b : voice x k=true) :
    may (p (k/3)).act (k%3)=true := by
  have v := (e.effect (k/3)).output
  have w : (p (k/3)).admit (pair x p (k/3))=
      (carry (control p) (receive p x) (k/3),receive p x (k/3)) := rfl
  rw [w,active e k b] at v
  have t : (lights (run x (length*(k/3))))[k%3]?=some true := by
    rw [voice] at b
    have r : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases r with a|a|a <;> simp only [a,lights,←run_add,offset] at b ⊢ <;> exact congrArg some b
  rw [v] at t
  rw [may,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  cases q : carry (control p) (receive p x) (k/3)
  · rw [q] at t;exact .inl t
  rw [q] at t;exact .inr t

def lamp (a : Literal.Token) := may (rule Universal.program a).act
def accept := Reach.gate Nine.fixed Literal.options lamp
def unit (s : Two.Config (Fin Universal.size)) := {Nine.unit s with admit:=accept}
def cards := plan (unit Station.template.s)

theorem periodic : Repeats cards Nine.fixed.period := by
  refine ⟨Nine.fixed.pos,Nine.fixed.aligned,fun j => ?_⟩
  have a := Nine.fixed.sameAddress j 1
  rw [Nat.mul_one] at a
  simp only [cards,plan,unit,Nine.unit,Sender.program,accept,a,Reach.same]

theorem allowed {j : Nat} (h : accept j=true) : Nine.fixed.openAt j=true :=
  (Reach.known _ _ _ h).1

theorem root {j : Nat} (h : accept j=true) (a : Nine.fixed.fromEast j=true) :
    j%3=2 ∧ Literal.select (j/3)=true := by
  obtain ⟨u,m,t⟩ := (Reach.known _ _ _ h).2 a
  have r : j=Nine.fixed.period*(j/Nine.fixed.period)+Nine.fixed.root u := by
    rw [←t,Nat.div_add_mod]
  have d : j%3=2 := by
    rw [r,Nat.add_mod,Nat.mul_mod,Nine.fixed.aligned]
    unfold Nine.Code.root
    omega
  exact ⟨d,(Literal.chosen m (g:=j/3) (by rw [show 3*(j/3)+2=j by omega];exact r)).1⟩

theorem first {w : List Literal.Token} (m : ∀i (l : i<w.length),w[i]∈Literal.options)
    {j : Nat} (s : Nine.fixed.Seed w j) : accept j=true := by
  obtain ⟨i,l,rfl⟩ := s
  rw [accept,Reach.gate,Nat.add_comm,Nat.add_mul_mod_self_left]
  exact Reach.start Nine.fixed Literal.options lamp (m i l)

variable {x : Row}

theorem heard (e : Fits x cards) (k : Nat) (b : voice x k=true) : accept (k/3)=true :=
  ((Bool.and_eq_true _ _).mp (active e k b)).1

theorem after (e : Fits x cards) (k : Nat) (b : voice x k=true) :
    accept (Nine.fixed.route 1 k)=true := by
  have u : lamp (Nine.fixed.address (k/3)) (k%3)=true := emitted e k b
  have d := Reach.closed Nine.fixed Literal.options lamp (heard e k b) (by omega) u
  rwa [Nat.div_add_mod] at d

theorem early (e : Fits x cards) : voice x 0=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  exact Bool.false_ne_true ((Bool.and_eq_true _ _).mp (active e 0 b)).2

end Rule30.Penta.Toll.Swift.Hold.Prune
