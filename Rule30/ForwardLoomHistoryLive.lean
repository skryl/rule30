import Rule30.ForwardLoomHistoryUnique

/-! A tie in the D branch keeps rewriting a nonempty closed
record forever. No empty-state clause is needed in the simulation. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
open Focus.Path (state)
open Duel (raw)

private theorem earlier {c : State} {i t : Nat} (h : ¬CTS.halted (At c t)) (l : i≤t) :
    ¬CTS.halted (At c i) := by
  intro z
  apply h
  rw [show t=i+(t-i) by omega,plus]
  have g (u : Nat) : At (At c i) u=At c i := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [At,iterateSource,show CTS.next (At c i)=At c i by rw [CTS.next,z]]
      exact ih
  rw [g];exact z

theorem rewrites (y : Bits) (h : rank y=0) (i : Nat) :
    ¬CTS.halted (At (atPhase 0 (stream (book [y]))) i) := by
  have pos (x : Bits) : 0<(stream (book [x])).length := by
    rw [lineSize]
    simp [book,closed,letters]
  induction i using Nat.strongRecOn generalizing y with
  | ind i ih =>
    have a := complete [y] (by simp [even,h])
    have e := a.arrival []
    simp only [List.append_nil,List.nil_append,List.map_cons,List.map_nil] at e
    by_cases l : i≤(stream (book [y])).length
    · apply earlier _ l
      rw [e]
      exact fun z => Nat.ne_of_gt (pos (down y)) (congrArg List.length z)
    rw [show i=(stream (book [y])).length+(i-(stream (book [y])).length) by omega,plus,e]
    apply ih _ (by have := pos y;omega)
    rw [division,h];rfl

theorem perpetual (m i : Nat) : ¬CTS.halted (state program (raw m m false) i) := by
  by_cases l : i<Duel.size m m
  · exact Duel.valid m m false i (by unfold Duel.index;omega)
  rw [state,show i=Duel.size m m+(i-Duel.size m m) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (state program (raw m m false) (Duel.size m m)) _)
  rw [Duel.writes,show Duel.line m m false=book [false::Duel.terms m m] by
    simp [book,Duel.line,Duel.tag,closed,letters]]
  exact rewrites _ (by rw [Duel.value];omega) _

theorem live {m n : Nat} {b : Bool} {i : Nat} (a : Couple.Path target (raw m n b) i) :
    ¬CTS.halted (state program (raw m n b) i) := by
  by_cases h : m≠n ∨ b=true
  · obtain ⟨j,e⟩ := (Duel.source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) f _ e
  have g : m=n := Classical.byContradiction fun z => h (.inl z)
  have r : b=false := Bool.eq_false_iff.mpr (fun z => h (.inr z))
  rw [r,g]
  exact perpetual _ _

end Rule30.SparseTag.History
