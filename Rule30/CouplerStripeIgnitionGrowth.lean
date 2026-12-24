import Rule30.CouplerStripeIgnitionSource

/-! Every orbit with pairwise distinct evolving words leaves
each bounded width for good. It must keep executing the physical
0010 instruction in the interior. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private def number : Word → Nat
  | [] => 1
  | b::w => 2*number w+b.toNat

private theorem bounds (w : Word) : 0<number w ∧ number w<2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [number,List.length_cons,Nat.pow_succ] <;>
      simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem unique {u w : Word} (h : number u=number w) : u=w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => rw [number,number] at h;have := bounds w;omega
  | cons b u ih =>
    cases w with
    | nil => rw [number,number] at h;have := bounds u;omega
    | cons c w =>
      have p : b=c ∧ number u=number w := by
        cases b <;> cases c <;> simp [number] at h ⊢ <;> omega
      rw [p.1,ih p.2]

variable {w : Word}

theorem Free.growing (h : Free w) (k : Nat) :
    ∃m,∀t≥m,k<(evolve w t).length := by
  have large (n : Nat) : ∃m,∀t≥m,n≤number (evolve w t) := by
    induction n with
    | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m,p⟩ := ih
      by_cases g : ∃s,number (evolve w s)=n
      · obtain ⟨s,e⟩ := g
        refine ⟨s+m+1,fun t l => ?_⟩
        have a := p t (by omega)
        have b : number (evolve w t)≠n := by
          intro r
          have := h _ _ (unique (r.trans e.symm))
          omega
        omega
      exact ⟨m,fun t l => Nat.lt_of_le_of_ne (p t l) fun a => g ⟨t,a.symm⟩⟩
  obtain ⟨m,c⟩ := large (2^(k+1))
  refine ⟨m,fun t l => ?_⟩
  have g := Nat.lt_of_le_of_lt (c t l) (bounds _).2
  by_cases e : (evolve w t).length≤k
  · exact False.elim (Nat.not_le_of_lt g (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem Free.recurs (h : Free w) (p : normal w) (k : Nat) :
    ∃t,k≤t ∧ k≤place w t ∧ 2*place w t+k<t ∧ k<(evolve w t).length ∧
      Pair (evolve w t) true false := by
  obtain ⟨m,g⟩ := h.growing (w.length+k)
  let s := m+9*k
  have z : ∃n,Retry (evolve (evolve w s) n) := by
    apply Classical.byContradiction
    intro e
    obtain ⟨j,l⟩ := h.growing (score (evolve w s)+2)
    have u := limited (p.always s) (fun i c => e ⟨i,c⟩) j
    have r := Nat.le_trans (scored _).1 u
    rw [←add] at r
    exact Nat.not_lt_of_ge r (l _ (by omega))
  obtain ⟨n,b⟩ := z
  obtain ⟨j,_,c⟩ := b.soon
  rw [←add,←add,←Nat.add_assoc] at c
  have a : 9*k≤s+n+j := by dsimp [s];omega
  have u := Nat.le_trans (traverses p k) (place_mono _ a)
  have r := g (s+n+j) (by dsimp [s];omega)
  have q := width w (s+n+j)
  exact ⟨s+n+j,by omega,u,by omega,by omega,c⟩

end Rule30.WriteChain.Ignition
