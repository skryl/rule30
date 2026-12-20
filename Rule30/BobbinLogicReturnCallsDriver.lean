import Rule30.BobbinLogicReturnCallsFlow

/-! Sufficient conditions for autonomous cyclic-tag simulation.
This file proves the implication. It assumes a closed family of
gap words. The finite compiler does not supply such a family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
open HiddenTile.Ivy.Fifo (Word line table takeOne)
set_option Elab.async false

structure Driver (p : CTS.Program) where
  initial : Nat → Code
  valid : Nat → Nat → Code → Prop
  start : ∀n,valid 0 n (initial n)
  done : ∀t f,valid t 0 f → f 0=[]
  rest : ∀t f,valid t 0 f → valid (t+1) 0 f
  renew : ∀t n f,valid t (n+1) f → ∀b,∃g,
    Transfers b n (table p t) f g ∧ valid (t+1) (length n (table p t) b) g

namespace Driver

variable {p : CTS.Program} (d : Driver p)

def install (w : Word) := literal (d.initial w.length) w

theorem live {f : Code} {t : Nat} {w : Word} (h : d.valid t w.length f) :
    (load f w).ones=[] ↔ w=[] := by
  cases w with
  | nil => exact iff_of_true (d.done _ _ h) rfl
  | cons b ys =>
    obtain ⟨_,a,_⟩ := d.renew t ys.length f h b
    exact iff_of_false (fun g => a.live (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp g).1).1) (by simp)

theorem runs (w : Word) (t : Nat) :
    let u := line p w t
    ∃f,d.valid t u.length f ∧
      turns (scan 0 (d.install w)) (12*t)=load f u := by
  dsimp only
  induction t with
  | zero =>
    refine ⟨_,d.start _,?_⟩
    rw [install,installed]
    rfl
  | succ t ih =>
    obtain ⟨f,a,r⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick,Nat.mul_succ,turns.add,r]
    cases h : line p w t with
    | nil =>
      rw [h] at a
      have m : load f []=⟨0,[]⟩ := by rw [load,row,d.done _ _ a]
      rw [m,dead,takeOne]
      -- At emptiness the tag tape stays empty. No further words
      -- need to be installed.
      exact ⟨_,d.rest t f a,m.symm⟩
    | cons b ys =>
      rw [h] at a
      obtain ⟨g,y,e⟩ := d.renew t ys.length f a b
      exact ⟨g,by rw [size];exact e,y.step _⟩

theorem binary (w : Word) (t : Nat) :
    ∃f,d.valid t (line p w t).length f ∧
      Fifo.read (d.install w) (stamp (d.install w) (12*t))=load f (line p w t) := by
  rw [Fifo.exact]
  exact d.runs w t

theorem exhaustion (w : Word) :
    (∃t,line source (d.install w) t=[]) ↔ ∃t,line p w t=[] := by
  rw [Fifo.halt]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨f,a,g⟩ := d.runs w t
    have j := Sample.eventually h (11*t)
    rw [show t+11*t=12*t by omega,g] at j
    exact ⟨t,(d.live a).mp j⟩
  rintro ⟨t,h⟩
  obtain ⟨f,a,g⟩ := d.runs w t
  exact ⟨12*t,by rw [g]; exact (d.live a).mpr h⟩

end Driver
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
