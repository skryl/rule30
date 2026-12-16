import Rule30.DoubleRelayBobbinTrackMirrorCopies

/-! Sharp limits on replacing authenticated openings by always-on moving tests for one fixed counter program on the eight-phase persistent latch. A stationary site and nonperiodic origin-dependent tests are outside this obstruction. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Queue.Diagonal (eastern)

/-- The test may use all rows from the proposed origin, including
arbitrarily many earlier rows before it reports. The clock information
about that origin is only its residue. -/
abbrev Test := Word → Nat → (Nat → Row) → Nat → (Nat → Row) → Prop

def sees (k M : Nat) (f : Test) (x y t : Nat) :=
  f ((tape x y).take k) (tape x y).length (eastern k (board x y))
    (t%M) (fun i => Ruler.frame (board x y) (t+i))

theorem Twin.sees_iff {k M a b D : Nat} (e : Twin k M a b D) (f : Test) (t : Nat) :
    sees k M f b a (D+t) ↔ sees k M f a b t := by
  have y : (fun i => Ruler.frame (board b a) (D+t+i))=
      (fun i => Ruler.frame (board a b) (t+i)) := by
    funext i
    rw [Nat.add_assoc,(e.same (t+i)).2]
  rw [sees,sees,e.early,e.equal,e.east,(e.same t).1,y]

/-- Even a single positive occurrence is unsound on some counter pair. -/
theorem no_periodic (k M : Nat) (h : 0<M) (f : Test) :
    ¬∀x y,halts x y ↔ ∃t,sees k M f x y t := by
  intro g
  obtain ⟨a,b,D,e⟩ := shadow k M h
  obtain ⟨t,r⟩ := (g a b).mp e.halting
  exact e.quiet ((g b a).mpr ⟨D+t,(e.sees_iff f t).mpr r⟩)

/-- Requiring arbitrarily late occurrences does not restore soundness. -/
theorem no_recurring (k M : Nat) (h : 0<M) (f : Test) :
    ¬∀x y,halts x y ↔ ∀N,∃t,N≤t ∧ sees k M f x y t := by
  intro g
  obtain ⟨a,b,D,e⟩ := shadow k M h
  apply e.quiet
  apply (g b a).mpr
  intro N
  obtain ⟨t,l,r⟩ := (g a b).mp e.halting N
  exact ⟨D+t,by omega,(e.sees_iff f t).mpr r⟩

/-- In particular no periodic test of any finite or infinite horizontal
moving strip can be exact. -/
theorem no_strip (M : Nat) (h : 0<M) (f : Nat → Row → Prop) :
    ¬∀x y,halts x y ↔ ∃t,f (t%M) (Ruler.frame (board x y) t) :=
  no_periodic 0 M h (fun _ _ _ i w => f i (w 0))

theorem aliases (k M : Nat) (h : 0<M) :
    ∃a b D,Twin k M a b D ∧ (∀n t,¬report b a n t) ∧
      ∃j,∀i,∃t,j+40*i≤t ∧ report a b (j+40*i) t ∧
        (D+t)%M=t%M ∧ nine (board b a) (j+40*i) (D+t) ∧
        (∀m,¬opening b a m (D+t)) ∧
        (∀s,Ruler.frame (board b a) (D+s)=Ruler.frame (board a b) s) := by
  obtain ⟨a,b,D,e⟩ := shadow k M h
  exact ⟨a,b,D,e,e.false_train⟩

end Rule30.DoubleRelay.Bobbin.Track.Mirror
