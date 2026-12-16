import Rule30.QueueVetoRaceAlias

/-! Spell the two words directly in consecutive temporal samples.
The first recognized word wins. Every later input is immaterial. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Monitor

def marker (f : Nat → Bool) (s : Nat) :=
  f s=false ∧ f (s+1)=false ∧ f (s+2)=false ∧ f (s+3)=true ∧
  f (s+4)=false ∧ f (s+5)=false ∧ f (s+6)=false ∧ f (s+7)=true ∧
  f (s+8)=false ∧ f (s+9)=false

theorem digit (f : Nat → Bool) (s : Nat) :
    history f (s+10)=68 ↔ marker f s := by
  have e (b : Bool) : b.toNat≤1 := by cases b <;> decide
  have h0 := e (f s)
  have h1 := e (f (s+1))
  have h2 := e (f (s+2))
  have h3 := e (f (s+3))
  have h4 := e (f (s+4))
  have h5 := e (f (s+5))
  have h6 := e (f (s+6))
  have h7 := e (f (s+7))
  have h8 := e (f (s+8))
  have h9 := e (f (s+9))
  have convert (b : Bool) : (b=false ↔ b.toNat=0) ∧ (b=true ↔ b.toNat=1) :=
    by cases b <;> decide
  simp only [marker,(convert _).1,(convert _).2]
  rw [history,history,history,history,history,history,history,history,history,history]
  omega

def Won (f : Nat → Bool) (u : Nat) (b : Bool) :=
  marker f u ∧ f (u+10)=(!b) ∧ ∀v<u,¬marker f v

theorem Decides.word {f : Nat → Bool} {t : Nat} {b : Bool}
    (h : Decides f t b) (l : 10≤t) : Won f (t-10) b := by
  obtain ⟨r,e,g⟩ := h.first
  refine ⟨(digit _ _).mp ?_,by rwa [Nat.sub_add_cancel l],?_⟩
  · rwa [Nat.sub_add_cancel l]
  intro v x z
  exact g (v+10) (by omega) ((digit _ _).mpr z)

theorem Won.unique {f : Nat → Bool} {u v : Nat} {b c : Bool}
    (w : Won f u b) (z : Won f v c) : u=v ∧ b=c := by
  have g := w.1
  have k := z.1
  by_cases p : u<v
  · exact False.elim (z.2.2 u p g)
  by_cases q : v<u
  · exact False.elim (w.2.2 v q k)
  have r : u=v := by omega
  subst v
  exact ⟨rfl,Bool.not_inj (w.2.1.symm.trans z.2.1)⟩

end Monitor

end Rule30.QueueVeto.Race
