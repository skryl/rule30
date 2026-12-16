import Rule30.DoubleRelayBobbinTrackExpansion

/-! Exhaustion bounds from tape lengths at intermediate times. Each
literal tag step can discard at most one bit, and the empty tape
absorbs all further steps. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {p : CTS.Program} (x : CTS.Config p)

def Peak (b : Nat) : Prop :=
  ∃t,b≤(iterateSource CTS.next x t).tape.length

theorem consumption {n : Nat} (h : CTS.halted (iterateSource CTS.next x n)) :
    x.tape.length≤n := by
  induction n generalizing x with
  | zero => rw [show x.tape=[] from h];exact Nat.le_refl _
  | succ n ih =>
    have a := ih (CTS.next x) h
    cases e : x.tape with
    | nil => exact Nat.zero_le _
    | cons b v =>
      cases b <;> simp [CTS.next,e] at a ⊢ <;> omega

theorem remaining {n : Nat} (h : CTS.halted (iterateSource CTS.next x n)) (t : Nat) :
    (iterateSource CTS.next x t).tape.length≤n-t := by
  induction t generalizing n x with
  | zero => exact consumption x h
  | succ t ih =>
    cases n with
    | zero =>
      have f : CTS.next x=x := by rw [CTS.next,show x.tape=[] from h]
      rw [iterateSource,f]
      simpa only [Nat.zero_sub] using ih x (n:=0) h
    | succ n =>
      rw [iterateSource,Nat.succ_sub_succ_eq_sub]
      exact ih _ h

theorem Peak.time {x : CTS.Config p} {b n : Nat} (g : Peak x b)
    (h : CTS.halted (iterateSource CTS.next x n)) : b≤n := by
  obtain ⟨t,l⟩ := g
  exact Nat.le_trans l (Nat.le_trans (remaining x h t) (Nat.sub_le _ _))

theorem Peak.lower {x : CTS.Config p} {b m : Nat} (g : Peak x b) (h : m≤b) : Peak x m := by
  obtain ⟨t,l⟩ := g
  exact ⟨t,Nat.le_trans h l⟩

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem loaded_length (v : List (Sym α)) :
    8*(v.length*a.size c)≤(a.loaded c v).tape.length := by
  change _≤(Weave.input (a.raw c v)).length
  rw [Weave.length,raw,tape_length,a.program_length c]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

variable {w : List α} (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))

include ne safe in
theorem peak (k : Nat) (active : iterateSource (step c) w k≠[]) :
    Peak (a.first c w) (8*((w.length+1)*2^k*a.size c)) := by
  obtain ⟨t,v,run,_,d,_⟩ := a.expansion c ne safe k active
  refine ⟨t,?_⟩
  rw [run]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ d)) (a.loaded_length c v)

include ne safe in
theorem amplified (k : Nat) (active : iterateSource (step c) w k≠[])
    (start : 0<k → kind c w=.localStep) :
    Peak (a.first c w) (8*((w.length+1)*a.capacity c^k*a.size c)) := by
  obtain ⟨t,v,run,_,d,e⟩ := a.expansion c ne safe k active
  have g : (w.length+1)*a.capacity c^k≤v.length := by
    by_cases h : k=0
    · subst k;exact d
    have l := Nat.pos_of_ne_zero h
    exact Nat.le_trans (e (start l) l) (padding_le v)
  refine ⟨t,?_⟩
  rw [run]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)) (a.loaded_length c v)

include ne safe in
theorem delay (k : Nat) (active : iterateSource (step c) w k≠[])
    {n : Nat} (h : CTS.halted (iterateSource CTS.next (a.first c w) n)) :
    8*((w.length+1)*2^k*a.size c)≤n :=
  (a.peak c ne safe k active).time h

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
