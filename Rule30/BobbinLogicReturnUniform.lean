import Rule30.BobbinLogicReturnUniformRelay

/-!
At each finite horizon there is one tile of any prescribed nonzero
signature whose orbit on **every** history, at every depth up to the
horizon, has the maximum possible length. This strengthens the
individual witness in Branch.sharp. The tile may depend on the horizon.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act below rep)
open Branch (Match rank matchValid)
set_option Elab.async false

theorem build (n : Nat) : ∀ w, Good w → ∃ u, Match u w ∧ Full n u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w h
    by_cases l : n ≤ 2
    · exact ⟨w,(matchValid 0).refl _,short h n l⟩
    obtain ⟨a,e⟩ : ∃ a, n=a+3 := ⟨n-3,by omega⟩
    subst n
    obtain ⟨b,bw,hb,g⟩ := choice w h
    have sm (i : Digit) := ih a (by omega) _ (g i)
    let v i := Classical.choose (sm i)
    have hs (i) : Match (v i) (child b i) ∧ Full a (v i) := Classical.choose_spec (sm i)
    let k := matchValid 0
    have d (i : Digit) := Branch.correctNode a (point i) (child b i) (v i) (k.sym (hs i).1)
    obtain ⟨c,u,p,t⟩ := patches (f := child b) (c' := v) d
    have sig : Match (u++b) w := k.trans (k.right p.signature b) bw
    have gu : Good (u++b) :=
      ⟨fun e => h.1 (sig.1.symm.trans e), fun e => h.2 (sig.2.symm.trans e)⟩
    exact ⟨u++b,sig,(relay hb p t).full gu (fun i => (hs i).2)⟩

variable {w : Tape} {m n : Nat}

/-- A shorter period on an initial segment would lift to a shorter
period upstairs, by the exponent bound on the remaining coordinates. -/
theorem Full.cut (h : Full n w) (l : m ≤ n)
    (add : rank n = rank m + rank (n-m)) : Full m w := by
  intro s size k
  refine ⟨?_,fun e => (Branch.sharp _ _).mpr e _ _ size⟩
  intro fixed
  let t : Tape := List.replicate (n-m) 0
  have st : t.length = n-m := List.length_replicate
  have z := Affine.multiply fixed (5 ^ rank (n-m))
  have d : 5 ^ rank n ∣ k * 5 ^ rank (n-m) := by
    apply (h (s++t) (by rw [List.length_append,size,st];omega) _).mp
    rw [rep.mul,Action.extend,z.1,z.2,←st,Branch.cancel]
  rw [add,Nat.pow_add] at d
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) d

def Front (h : Nat) (w : Tape) := ∀ j, j ≤ h → Full j w

theorem signature (n : Nat) (w : Tape) (h : Good w) : ∃ u, Match u w ∧ Front n u := by
  obtain ⟨u,e,f⟩ := build (3*(n/3)+2) w h
  exact ⟨u,e,fun j l => f.cut (by omega) (by unfold rank; omega)⟩

theorem uniform (n : Nat) : ∃ u, Front n u := by
  obtain ⟨u,_,f⟩ := signature n [3,4] (by decide)
  exact ⟨u,f⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
