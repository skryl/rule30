import Rule30.TrackQuorumTripleAddress

/-! A clockless receiver. A zero advances the state modulo three.
A one reports exactly in state zero and then resets to zero. -/
namespace Rule30.TrackQuorum.Triple
open TrackPairRead.Serial (armed)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def step (s : Fin 3) (h : Bool) : Fin 3 :=
  if h then 0 else ⟨(s.val+1)%3,Nat.mod_lt _ (by decide)⟩

def state (f : Nat → Bool) : Nat → Fin 3
  | 0 => 0
  | n+1 => step (state f n) (f n)

def fires (f : Nat → Bool) (n : Nat) := f n && decide ((state f n).val=0)

def quiet (f : Nat → Bool) (s t : Nat) := ∀i,s≤i → i<t → f i=false
def encode (v : Bool) : Nat := if v then 2 else 0

variable {p : CTS.Program} {f : Nat → Bool} {s t u : Nat}

theorem coast (l : s≤t) (g : quiet f s t) :
    (state f t).val=((state f s).val+(t-s))%3 := by
  induction l with
  | refl =>
    rw [Nat.sub_self,Nat.add_zero,Nat.mod_eq_of_lt (state f s).isLt]
  | @step t e ih =>
    have a := ih (fun i h w => g i h (by omega))
    rw [state,step,if_neg (by rw [g t e (by omega)];decide)]
    dsimp only
    rw [a,Nat.mod_add_mod]
    rw [Nat.succ_sub e,Nat.add_assoc]

theorem after (l : s<t) (h : f s=true) (g : quiet f (s+1) t) :
    (state f t).val=(t-(s+1))%3 := by
  rw [coast (show s+1≤t from l) g,state,step,if_pos h]
  simp

theorem initial (p : CTS.Program) (f : Nat → Bool) :
    (state (copies p f) (base p 0)).val=0 := by
  have e : quiet (copies p f) 0 (base p 0) := by
    intro i _ l
    apply Bool.eq_false_iff.mpr
    intro h
    have := (within (high h).1).1
    have := later p 0 (index p i) (Nat.zero_le _)
    omega
  rw [coast (Nat.zero_le _) e,state]
  simpa using (band p 0).2

theorem blank (h : f t=false) : quiet (copies p f) (base p t) (base p (t+1)) := by
  intro i l r
  exact Bool.eq_false_iff.mpr (fun g => Bool.false_ne_true (h.symm.trans (region g l r).2))

theorem entry (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    quiet (copies p f) (base p t) (a p t) := by
  have := order p t
  intro i l r
  apply Bool.eq_false_iff.mpr
  intro j
  have e := (region j l (by omega : i<base p (t+1))).1
  unfold day at e
  omega

theorem gaps (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    quiet (copies p f) (a p t+1) (b p t) ∧ quiet (copies p f) (b p t+1) (c p t) ∧
      quiet (copies p f) (c p t+1) (base p (t+1)) := by
  have := order p t
  refine ⟨?_,?_,?_⟩ <;> intro i l r <;> apply Bool.eq_false_iff.mpr <;> intro g <;>
    have e := (region g (t:=t) (by omega) (by omega)).1 <;> unfold day at e <;> omega

theorem aligned (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    (state (copies p f) (base p t)).val=encode (armed f t) := by
  induction t with
  | zero => exact initial p f
  | succ t ih =>
    rw [armed.eq_2]
    have m := (band p (t+1)).2
    have l := order p t
    cases e : f t with
    | false =>
      rw [if_neg (by decide : ¬false=true),coast (by omega : base p t≤base p (t+1)) (blank e),ih]
      have := (band p t).2
      cases armed f t <;> simp only [encode,Bool.false_eq_true,if_true,if_false] <;> omega
    | true =>
      have g : copies p f (c p t)=true := (value f (t:=t) (.inr (.inr rfl))).trans e
      rw [if_pos rfl,after (by omega) g (gaps p f t).2.2]
      have h := (residues p t).2.2
      unfold encode
      simp only [decide_eq_true_eq]
      split <;> split at h <;> omega

end Rule30.TrackQuorum.Triple
