import Rule30.QuickMixerTail

/-! A silent operation starts at the mixer register and restores
the same representation. The western rail after the operation is
arbitrary. No marker 00001 appears during the operation. -/
namespace Rule30.Quick.Islands
open Decade (Schedule Rail packed rewind)
open Seven.Mixer (Good)

def watch := Seven.Mixer.mark false

structure Quiet (f : Schedule) (n : Nat) (v w : Bool) (x : Nat) : Prop where
  legal : Decade.Accepts x f n
  next : Good w (Decade.word x f n)
  clear : ∀ t<n,Decade.word x f t%32≠16

def State (r : Rail) (v : Bool) (u : Row) :=
  ∃ x,Good v x ∧ u=packed r x

theorem State.read {r : Rail} {v : Bool} {u : Row} (h : State r v u) :
    u 7=v ∧ u 9=v := by
  obtain ⟨_,h,rfl⟩ := h
  exact Seven.Mixer.stored h

def Silent (u : Row) (n : Nat) := ∀ t<n,¬watch.fires (run u t)

theorem Silent.add {u : Row} {m n : Nat} (a : Silent u m)
    (b : Silent (run u m) n) : Silent u (m+n) := by
  intro t h
  by_cases l : t<m
  · exact a _ l
  rw [show t=m+(t-m) by omega,run_add]
  exact b _ (by omega)

theorem travel {r : Rail} {v w : Bool} {u : Row} {n : Nat} {f : Schedule}
    (a : ∀ {x},Good v x → Quiet f n v w x)
    (h : State (rewind r f 0 n) v u) :
    Silent u n ∧ State r w (run u n) := by
  obtain ⟨x,g,rfl⟩ := h
  have q := a g
  refine ⟨?_,_,q.next,q.legal.final r⟩
  intro t l
  change ¬(Seven.Mixer.mark false).fires (run (Decade.start r f n x) t)
  rw [q.legal.run _ _ (by omega),Seven.Mixer.fires]
  exact q.clear _ l

end Rule30.Quick.Islands
