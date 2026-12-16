import Rule30.DoubleRelayBobbinTrackBurstTail

/-! Protect a whole detector window against an arbitrary finite list
of suppressed samples. Each extra inert frame at launch guarantees at
least three additional disjoint windows on the terminating branch.
The compiler and detector are independent of the loss budget. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

namespace Burst
variable {p : CTS.Program} {x : CTS.Config p} {j n m : Nat}

def Report (x : CTS.Config p) (n : Nat) (loss : List Nat) :=
  ∃j,Burst x j n ∧ ∀i,i<n → j+8*i∉loss

theorem survive (loss : List Nat) (b : Burst x j m) (h : (loss.length+1)*n≤m) :
    ∃t,j≤t ∧ t+8*n≤j+8*m ∧ Burst x t n ∧ ∀i,i<n → t+8*i∉loss := by
  generalize e : loss.length=k at h
  induction k using Nat.strongRecOn generalizing loss j m with
  | ind k ih =>
    by_cases a : ∀i,i<n → j+8*i∉loss
    · rw [Nat.succ_mul] at h
      refine ⟨j,Nat.le_refl _,by omega,?_,a⟩
      intro i l
      exact b i (by omega)
    let keep := fun t => decide (j+8*n≤t)
    let rest := loss.filter keep
    have u : rest.length<k := by
      rw [←e]
      apply List.length_filter_lt_length_iff_exists.mpr
      apply Classical.byContradiction
      intro q
      apply a
      intro i hi l
      exact q ⟨_,l,by simp [keep];omega⟩
    rw [Nat.succ_mul] at h
    have v := Nat.mul_le_mul_right n (show rest.length+1≤k by omega)
    obtain ⟨t,l₁,l₂,r,d⟩ := ih _ u (j:=j+8*n) rest
      (b.window (i:=n) (m:=m-n) (by omega)) rfl (by omega)
    -- The surviving window supplied by the tail may be chosen there.
    exact ⟨t,by omega,by omega,r,by
      intro i h l
      apply d i h
      exact List.mem_filter.mpr ⟨l,by simp [keep];omega⟩⟩

theorem protect (loss : List Nat) (b : Burst x j m) (h : (loss.length+1)*n≤m) :
    Report x n loss := by
  obtain ⟨t,_,_,r,f⟩ := survive loss b h
  exact ⟨t,r,f⟩

end Burst

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem burst_frames {w : List α} {v : List (Sym α)}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀i,iterateSource (step c) w i≠[] → Ready c (iterateSource (step c) w i))
    (p : Packed true w v) (loss : List Nat) (budget : loss.length<3*v.length) :
    Burst.Report (boundary (a.program c) (a.raw c v)) a.threshold loss ↔
      Halts (step c) (·=[]) w := by
  constructor
  · rintro ⟨j,b,_⟩
    exact a.burst_sound c ne safe ⟨v,p,rfl⟩ (Nat.le_refl _) b
  intro g
  obtain ⟨t,k,h,r⟩ := a.burst_tail c ne safe p g
  apply Burst.protect loss (Burst.from_tail (a.program_pos c) r)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show loss.length+1≤3*v.length by omega))
  rw [Nat.mul_comm 3 v.length,Nat.mul_assoc]
  have d : 3*a.threshold≤4*a.capacity c := by
    have := a.capacity_min c
    unfold threshold
    omega
  have y := Nat.mul_le_mul_left v.length d
  rw [←Nat.mul_assoc v.length 4,Nat.mul_comm v.length 4,Nat.mul_assoc] at y
  omega

def protectedWord (w : List α) (d : Nat) :=
  a.raw c (List.replicate d .junk ++ (mark true w ++ [.last]))

theorem burst_protected {w : List α}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀i,iterateSource (step c) w i≠[] → Ready c (iterateSource (step c) w i))
    (hw : w≠[]) (d : Nat) (loss : List Nat)
    (budget : loss.length<3*(d+w.length+1)) :
    Burst.Report (boundary (a.program c) (a.protectedWord c w d)) a.threshold loss ↔
      Halts (step c) (·=[]) w := by
  have p : Packed true w (List.replicate d .junk ++ (mark true w ++ [.last])) := by
    clear budget
    induction d with
    | zero => exact initial hw
    | succ d ih => exact .junk ih
  apply a.burst_frames c ne safe p loss
  have e : (mark true w).length=w.length := by cases w <;> simp [mark]
  simpa only [List.length_append,List.length_replicate,e,List.length_cons,List.length_nil,
    Nat.add_assoc] using budget

theorem burst {w : List α} (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀i,iterateSource (step c) w i≠[] → Ready c (iterateSource (step c) w i))
    (hw : w≠[]) :
    (∃j,Burst (boundary (a.program c) (a.input c w)) j a.threshold) ↔
      Halts (step c) (·=[]) w := by
  simpa [Burst.Report,protectedWord,input] using
    a.burst_protected c ne safe hw 0 [] (by simp)

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
