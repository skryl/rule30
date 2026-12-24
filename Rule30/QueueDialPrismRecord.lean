import Rule30.QueueDialPrismMirror

/-! The endpoint listens only for a packet with its first-visit bit
set. Any three consecutive record packets have ages r, 2r and 4r. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Tint (Packet power)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

abbrev Feed := Nat → Option Packet

def bell (feed : Feed) (s : Nat) := ∃c,feed s=some (c,true)

def first (feed : Feed) (s r : Nat) :=
  s≤r ∧ bell feed r ∧ ∀u,s≤u → u<r → ¬bell feed u

theorem unique (feed : Feed) (s r t : Nat) (g : first feed s r) (h : first feed s t) : r=t := by
  rcases Nat.lt_trichotomy r t with l|l|l
  · exact False.elim (h.2.2 _ g.1 l g.2.1)
  · exact l
  exact False.elim (g.2.2 _ h.1 l h.2.1)

variable (p : CTS.Program) (w : Word)

theorem struck (s : Nat) : bell (Tint.output p w) s ↔ ∃i,s=power p w i := by
  constructor
  · rintro ⟨c,a⟩
    have f : ∀n,Tint.relay p w s n=some (c,true) → ∃i,s=power p w i := by
      intro n
      induction n with
      | zero => simp [Tint.relay]
      | succ n ih =>
        rw [Tint.relay]
        split
        · next h =>
          intro e
          obtain ⟨i,d,g,rfl⟩ := (Tint.tagged p w s n).mp h
          rw [Tint.fresh p w _ _ _ g] at e
          have z : d=0 := of_decide_eq_true (Prod.mk.inj (Option.some.inj e)).2
          exact ⟨i,by simp [g,z]⟩
        exact ih
    exact f _ a
  rintro ⟨i,rfl⟩
  exact ⟨_,Tint.received p w (power p w i) i 0 (by simp)⟩

theorem twice (i : Nat) : power p w (i+1)=power p w i*2 := by
  rw [Tint.power,Tint.rank,←Nat.add_assoc,Nat.pow_succ,Tint.power,Tint.rank]

theorem record (s a : Nat) (f : ∃i,a=power p w i) (lo : s≤a) (hi : a<2*s) (r : Nat) :
    first (Tint.output p w) s r ↔ r=a := by
  have h : first (Tint.output p w) s a := by
    refine ⟨lo,(struck ..).mpr f,?_⟩
    intro u l g z
    obtain ⟨i,rfl⟩ := f
    obtain ⟨j,rfl⟩ := (struck ..).mp z
    have m : j+1≤i := Nat.lt_of_not_ge fun b => Nat.not_le.mpr g (Tint.earlier p w b)
    have y := Tint.earlier p w m
    rw [twice] at y;omega
  exact ⟨fun g => unique _ _ _ _ g h,fun e => e.symm ▸ h⟩

theorem another (a : Nat) (f : ∃i,a=power p w i) :
    ∃i,a*2=power p w i := by
  obtain ⟨i,rfl⟩ := f
  exact ⟨i+1,(twice ..).symm⟩

theorem consecutive (a : Nat) (f : ∃i,a=power p w i) (r : Nat) :
    first (Tint.output p w) (a+1) r ↔ r=a*2 := by
  have g : 0<a := by obtain ⟨i,rfl⟩ := f;exact Tint.positive ..
  exact record _ _ _ _ (another p w a f) (by omega) (by omega) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
