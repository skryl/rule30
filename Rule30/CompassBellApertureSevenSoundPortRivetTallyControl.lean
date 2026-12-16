import Rule30.CompassBellApertureSevenSoundPortRivetTallyEarly

/-! The leading occupancy at command six is the value at +5.
It propagates to the complementary bit at +6 after one step.
Changing it changes precisely this one bit of the entire new row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def frame (p : Data) (g : Bool) :=
  ((evolve (panel p) 21) ^^^ (if g=unequal p then 0 else 16))%2^25

structure Control (x : Row) (d : Int) (p : Data) (g : Bool) : Prop where
  lower : Lower x d 3
  code : Has x (d+1) 25 (frame p g)

variable {x : Row} {d : Int} {p : Data} {g : Bool}

theorem Start.control (h : Start x d p) :
    Control (run x 21) d p (unequal p) := by
  refine ⟨h.receives.2.phase (by decide),?_⟩
  intro i l
  rw [frame,if_pos rfl,Nat.xor_zero,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    h.window (by decide) (by omega),sample,Nat.sub_self,Nat.zero_add]

theorem Control.values (h : Control x d p g) :
    x (d+1)=false ∧ x (d+2)=true ∧ x (d+4)=true ∧ x (d+5)=g ∧ x (d+6)=true := by
  have a : x (d+1)=(frame p g).testBit 0 := by simpa using (h.code 0 (by decide)).symm
  rw [a,show d+2=d+1+↑(1:Nat) by omega,show d+4=d+1+↑(3:Nat) by omega,
    show d+5=d+1+↑(4:Nat) by omega,show d+6=d+1+↑(5:Nat) by omega,
    ←h.code 1 (by decide),←h.code 3 (by decide),←h.code 4 (by decide),←h.code 5 (by decide)]
  clear h a
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> cases g <;> decide +kernel

theorem Control.state (h : Control x d p g) : sixth x d=track g := by
  rw [sixth,h.values.1,h.values.2.1,h.values.2.2.2.1]
  cases g <;> rfl

theorem Start.sixth (h : Start x d p) : view x d 6=(current p 6).tape :=
  h.control.state.trans (tapeSix p).symm

theorem Control.assign (h : Control x d p g) (b : Bool) :
    Control (Tower.trial x (d+5) b) d p b := by
  have test : ∀u v a b : Bool,∀i : Fin 25,
      (frame (u,v) b).testBit i.val=
        (if i.val=4 then b else (frame (u,v) a).testBit i.val) := by decide +kernel
  refine ⟨?_,?_⟩
  · intro i
    rw [Tower.trial,if_neg (by omega),h.lower]
  intro i l
  simp only [Tower.trial,show d+1+↑i=d+5 ↔ i=4 by omega,←h.code i l]
  exact test p.1 p.2 g b ⟨i,l⟩

theorem Control.stored (h : Control x d p g) : Rule30.step x (d+6)=(!g) := by
  rw [Rule30.step,show d+6-1=d+5 by omega,h.values.2.2.2.1,h.values.2.2.2.2]
  simp [localRule]

theorem Control.wire (h : Control x d p g) (b : Bool) :
    Rule30.step (Tower.trial x (d+5) b)=Tower.trial (Rule30.step x) (d+6) (!b) := by
  funext i
  by_cases same : i=d+6
  · subst i
    rw [(h.assign b).stored,Tower.trial,if_pos rfl]
  rw [Tower.trial,if_neg same,Rule30.step,Rule30.step]
  by_cases k : i=d+5
  · subst i
    simp [Tower.trial,show d+5+1=d+6 by omega,h.values.2.2.2.2,localRule] <;> omega
  by_cases k' : i=d+4
  · subst i
    simp [Tower.trial,h.values.2.2.1,localRule] <;> omega
  rw [Tower.trial,if_neg (by omega),Tower.trial,if_neg k,Tower.trial,if_neg (by omega)]

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
