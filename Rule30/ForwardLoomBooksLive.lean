import Rule30.ForwardLoomBooksInterval

/-! A balanced finite list of closed records stays nonempty
through each simultaneous halving. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank down division)
open Focus.Path (state)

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

theorem rewrites (x : Bits) (ys : Records) (h : zero (x::ys)) (i : Nat) :
    ¬CTS.halted (At (atPhase 0 (stream (book (x::ys)))) i) := by
  have pos (a : Bits) (b : Records) : 0<(stream (book (a::b))).length := by
    rw [lineSize,show book (a::b)=closed a++book b from rfl]
    simp [closed,letters]
    omega
  induction i using Nat.strongRecOn generalizing x ys with
  | ind i ih =>
    have a := complete (x::ys) (fun w m => by rw [h w m];rfl)
    have e := a.arrival []
    simp only [List.append_nil,List.nil_append,List.map_cons] at e
    by_cases l : i≤(stream (book (x::ys))).length
    · apply earlier _ l
      rw [e]
      exact fun z => Nat.ne_of_gt (pos (down x) (ys.map down)) (congrArg List.length z)
    rw [show i=(stream (book (x::ys))).length+(i-(stream (book (x::ys))).length) by omega,
      plus,e]
    apply ih _ (by have := pos x ys;omega)
    rw [←List.map_cons]
    intro w g
    obtain ⟨u,d,rfl⟩ := List.mem_map.mp g
    rw [division,h u d];rfl

variable (xs : Line) (b : Bool)

theorem perpetual (h : charge xs=0) (i : Nat) :
    ¬CTS.halted (state program (raw xs false) i) := by
  by_cases l : i<size xs
  · exact valid xs false i (by unfold index;omega)
  rw [state,show i=size xs+(i-size xs) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (state program (raw xs false) (size xs)) _)
  obtain ⟨x,ys,rfl⟩ := all xs
  rw [writes,bookEq]
  exact rewrites _ _ ((exact x ys).mp h) _

theorem steady (i : Nat) (a : Couple.Path target (raw xs b) i) :
    ¬CTS.halted (state program (raw xs b) i) := by
  by_cases h : charge xs≠0 ∨ b=true
  · obtain ⟨j,e⟩ := (source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e
  have g : charge xs=0 := Classical.byContradiction fun z => h (.inl z)
  have r : b=false := Bool.eq_false_iff.mpr (fun z => h (.inr z))
  rw [r]
  exact perpetual _ g _

end Rule30.SparseTag.Books
