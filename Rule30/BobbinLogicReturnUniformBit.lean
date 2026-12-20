import Rule30.BobbinLogicReturnUniformDriver

/-!
A finite online radix-25 transducer with an actual binary output.
The third bit at the queue head carries the result two sweeps after
the corresponding write phase. The binary word evolves using only
the original cyclic appendants, with no supplied phases or rewrites.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (rep)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def Writes (h : Nat) (m : Tape) (p : Digit) (l w r : Tape) (f : Nat → Nat → Bool) :=
  ∀ j, j<h → ∀ a, Head (lead m (setup p l w r a) (3*j+3)) (word f j a)

theorem output {w : Tape} (h : Nat) (t : Front (3*h) w) (m : Tape)
    (p : Digit) (l r : Tape) (f : Nat → Nat → Bool) :
    ∃ v, Writes h m p l w (r++v) f := by
  induction h with
  | zero => exact ⟨[],fun j e => False.elim (by omega)⟩
  | succ h ih =>
    obtain ⟨v,z⟩ := ih fun j b => t j (by omega)
    obtain ⟨u,k,g⟩ := driver m (fun _ _ => rfl) (stage (j := h) (w := w)
      (fun j b => t j (by omega)) p l (r++v) f)
    have a (x : Nat) : setup p l w (r++(v++u)) x =
        extend (setup p l w (r++v) x) u := by simp [extend,setup,List.append_assoc]
    refine ⟨v++u,?_⟩
    intro j b x
    rw [a]
    by_cases e : j=h
    · subst j; exact g x
    rw [lead_eq m (k x) _ (by omega)]
    exact z j (by omega) x

/-- One leading tape m and one population tile w suffice for every
program at the chosen horizon h. The suffix v encodes the program,
and the only varying input is the count a. The queue may have arbitrary
flanks l and r between these fixed parts. Results are raw bits at index
two on source sweep boundaries. No fixed physical alarm is asserted. -/
theorem binary (h : Nat) : ∃ m w, ∀ p l r (f : Nat → Nat → Bool), ∃ v, ∀ j, j<h → ∀ a,
    let x := Energy.literal p (m++l++rep w a++(r++v))
    (line source x (stamp x (3*j+5)))[2]? = some (f j (a % 25^(j+1))) := by
  obtain ⟨m,_,e⟩ := pilot (3*h+1)
  obtain ⟨w,t⟩ := uniform (3*h)
  refine ⟨m,w,?_⟩
  intro p l r f
  obtain ⟨v,g⟩ := output h t m p (m++l) r f
  refine ⟨v,fun j q a => ?_⟩
  let s := setup p (m++l) w (r++v) a
  have l' : 3*j+3 < 3*h+1 := by omega
  obtain ⟨u,k⟩ := birthAt e l' s (l++rep w a++(r++v)) (by simp [s,setup,List.append_assoc])
  change (bits s (3*j+3+2))[2]? = _
  rw [k]
  exact g j q a u

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
