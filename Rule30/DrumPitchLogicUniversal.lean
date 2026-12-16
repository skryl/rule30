import Rule30.DrumPitchLogicBridge

/-! The moving observer samples every group without inspecting a token,
a phase or even a slot boundary. One external copy line remains. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open Penta
open Triad (Token)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {Q : Type} {p : Counter.Program Q} {c : Pitch.Code Q} {d : Token Q}
    {s : Two.Config Q} {f : Stream}

def observe (c : Pitch.Code Q) (f : Stream) (i : Nat) :=
  alarm f (i/Pitch.width c.size) (i%Pitch.width c.size)

theorem occurrence (h : Running p c d s f) (n : Nat) :
    (∃i,Pitch.width c.size*n≤i ∧ observe c f i=true) ↔
      ∃j,n≤j ∧ Pitch.flag p c d (points p c d f) j=true := by
  have pos := Nat.zero_lt_of_lt (Pitch.widthLarge c)
  constructor
  · rintro ⟨i,l,a⟩
    rw [observe,reports h _ _ (Nat.mod_lt i pos),Bool.and_eq_true] at a
    exact ⟨_,(Nat.le_div_iff_mul_le pos).mpr (Nat.mul_comm _ _ ▸ l),a.2⟩
  rintro ⟨j,l,a⟩
  refine ⟨_,Nat.mul_le_mul_left (Pitch.width c.size) l,?_⟩
  rw [observe,Nat.mul_div_cancel_left _ pos,Nat.mul_mod_right,reports h _ _ pos,a]
  rfl

theorem detects (h : Running p c d s f) :
    (∃i,observe c f i=true) ↔ ∃k,Triad.output p s k=true := by
  have z := occurrence h 0
  simp only [Nat.mul_zero,Nat.zero_le,true_and] at z
  exact z.trans (Pitch.detects (wired h))

theorem repeats (h : Running p c d s f) :
    (∀n,∃i,n≤i ∧ observe c f i=true) ↔ ∃i,observe c f i=true := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨i,_,e⟩ := a 0
    exact ⟨i,e⟩
  intro a n
  have r := (Pitch.repeats (wired h)).mpr
    ((Pitch.detects (wired h)).mpr ((detects h).mp a)) n
  obtain ⟨i,l,e⟩ := (occurrence h n).mpr r
  exact ⟨i,Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.zero_lt_of_lt (Pitch.widthLarge c))) l,e⟩

def signal (p : Two.CM.Table) (σ : Two.CM.State) :=
  observe Pitch.fixed (machine Universal.program Pitch.fixed Pitch.dummy (Triad.instanceFor p σ))

theorem universal (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃i,signal p σ i=true) ↔ Two.CM.Terminates p σ := by
  let s := Triad.instanceFor p σ
  have g : Running Universal.program Pitch.fixed Pitch.dummy s
      (machine Universal.program Pitch.fixed Pitch.dummy s) := actual ..
  exact (detects g).trans (Triad.universal p σ)

theorem recurrent (p : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃i,n≤i ∧ signal p σ i=true) ↔ Two.CM.Terminates p σ := by
  let s := Triad.instanceFor p σ
  have g : Running Universal.program Pitch.fixed Pitch.dummy s
      (machine Universal.program Pitch.fixed Pitch.dummy s) := actual ..
  exact (repeats g).trans (universal p σ)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
