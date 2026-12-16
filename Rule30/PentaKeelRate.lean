import Rule30.PentaKeelPatch

/-! With short appendants the binary field width advances at exactly
one bit per visit, independently of every response. -/
namespace Rule30.Penta.Keel
open Sail (panel ray)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Short (p : CTS.Program) := ∀ k b,(Veil.issue p k b).length≤2

def Fits (i : Nat) (c : Job) :=
  c.j≤i ∧ c.r≤i ∧ c.tape.length≤i ∧
  (header c.mode).2.1≤i+1 ∧ (header c.mode).2.2≤2

theorem fits (p : CTS.Program) (l : Short p) (i : Nat) (c : Job)
    (h : Fits i c) (b : Bool) : Fits (i+1) (action p c b) := by
  rcases c with ⟨j,r,v,(_|_)⟩
  · rename_i f a
    have : f.toNat≤1 := by cases f <;> decide
    rcases a with _|z <;>
      simp only [Fits,action,commit,header,probe,service] at h ⊢
    · omega
    have zz : (!z).toNat≤1 := by cases z <;> decide
    by_cases g : z=b <;> cases f <;> by_cases q : r%2=0 <;>
      simp [g,q,header] <;> omega
  · rename_i k n
    have z := l k b
    cases n <;> simp only [Fits,action,header,service,List.length_tail,List.length_append,
      List.length_cons,List.length_nil] at h ⊢ <;> omega

theorem phaseSmall (p : CTS.Program) (i : Nat) (c : Job)
    (h : Fits i c) (b : Bool) : phase (action p c b)<2^(i+2) := by
  have a := h.2.1
  generalize e : action p c b=y
  have t : y.r≤c.r+1 ∧ ((∃k n,y.mode=.live k n) → y.r=c.r) := by
    subst y
    rcases c with ⟨j,r,v,(_|_)⟩
    · rename_i f u
      cases u <;> simp only [action,commit]
      all_goals repeat' split
      all_goals simp [probe,service]
    · rename_i k n
      cases n <;> simp [action,service]
  have z := Nat.two_pow_pos i
  have g : 2^y.r≤2^i*2 := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [phase,Nat.pow_add,show 2^2=4 by rfl]
  split
  · omega
  · omega
  · rename_i k e
    have v : 2^y.r≤2^i := Nat.pow_le_pow_right (by decide) (by rw [t.2 ⟨_,_,e⟩];exact a)
    have d := Nat.mod_lt (k+1-y.r/2) (Nat.two_pow_pos (y.r+1))
    rw [Nat.pow_succ] at d
    rw [slot]
    cases y.tape.head?.getD false <;> simp <;> omega
  · rename_i k n e
    have d := Nat.mod_lt (k+y.tape.length+1-y.r/2) (Nat.two_pow_pos (y.r+1))
    rw [Nat.pow_succ] at d
    rw [slot];omega

theorem encBound (v : Word) : enc v+2≤2^(v.length+1) := by
  induction v with
  | nil => decide
  | cons b v ih =>
    rw [enc,List.length_cons,Nat.pow_succ _ (v.length+1)]
    cases b <;> simp <;> omega

theorem headerBound (m : Mode) : (header m).1≤3 := by
  cases m with
  | live => exact Nat.le_refl _
  | probe f o => rcases o with _|(_|_) <;> decide +revert

theorem fitsBudget {i : Nat} {c : Job} (h : Fits (i+1) c)
    (a : phase c<2^(i+2)) : ceiling (fields c)<2^(i+2) := by
  obtain ⟨b,d,f,k,n⟩ := h
  have z : i+2<2^(i+2) := Nat.lt_two_pow_self
  have y : 2^2≤2^(i+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have u := headerBound c.mode
  have v := Nat.le_trans (encBound c.tape) (Nat.pow_le_pow_right (by decide)
    (show c.tape.length+1≤i+2 by omega))
  simp only [fields,ceiling]
  omega

theorem pace (p : CTS.Program) (l : Short p) (i : Nat) (c : Job) (h : Fits i c)
    (b : Bool) (u : Nat) (d : width u=i+1) :
    size u (action p c b)=i+2 := by
  have v := fits p l i c h b
  have o := v.2.1
  have y := fitsBudget v (phaseSmall p i c h b)
  have z : (ceiling (fields (action p c b))).log2<i+2 := by
    by_cases g : ceiling (fields (action p c b))=0
    · rw [g,Nat.log2_zero];omega
    exact (Nat.log2_lt g).mpr y
  rw [size,d];omega

end Rule30.Penta.Keel
