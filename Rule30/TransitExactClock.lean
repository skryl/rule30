import Rule30.TransitClassification
import Rule30.TransitSynchrony

/-!
At width m the common divisor of identity word lengths is the
largest power of two strictly below m, taking one at widths zero
and one. Every action has a single residue modulo that divisor and
admits all sufficiently large lengths in that residue.
-/
namespace Rule30.Transit.Clock
open Arithmetic Controlled.Exact Synchrony

def bits (m : Nat) := (m-1).log2
def modulus (m : Nat) := 2^(bits m)

theorem bound (m : Nat) : bits m ≤ m :=
  Nat.le_trans (Nat.log2_le_self _) (Nat.sub_le _ _)

theorem fits (m : Nat) : m ≤ 2^(bits m + 1) := by
  unfold bits
  have h := Nat.lt_log2_self (n:=m-1)
  omega

theorem equal_residue {m : Nat} {u v : Word} (h : Equivalent m u v) :
    u.length % modulus m = v.length % modulus m := by
  by_cases e : m-1 = 0
  · simp [modulus,bits,e,Nat.mod_one]
  have p := Nat.log2_self_le e
  exact Integrals.length_mod h (h:=bits m) (by unfold bits;omega)

theorem exact_clock (m L : Nat) (w : Word) :
    (∃ v : Word, v.length % 2^m = L % 2^m ∧ Equivalent m v w) ↔
      L % modulus m = w.length % modulus m := by
  constructor
  · rintro ⟨v,e,h⟩
    exact (restrict_mod e (bound m)).symm.trans (equal_residue h)
  · intro e
    exact (classification (packet w)).mp
      ((recorded m w).retime (fits m) e.symm)

theorem identity (m : Nat) :
    ∃ v : Word, v.length % 2^m = modulus m % 2^m ∧ Equivalent m v [] := by
  apply (exact_clock m (modulus m) []).mpr
  simp

/-- A necessary condition on the duration, valid for physical and
freely supplied controls. -/
def Allowed (a : Request) (t : Nat) :=
  t % modulus a.width = a.program.length % modulus a.width

theorem necessary {a : Request} {t : Nat} (h : Free a t) : Allowed a t := by
  obtain ⟨v,rfl,e⟩ := h
  exact equal_residue e

theorem finite_bound (a : Request) (r : Nat) :
    ∃ N, ∀ j, j < r → Allowed a j →
      ∃ u, u ≤ N ∧ u % 2^a.width = j % 2^a.width ∧ Free a u := by
  induction r with
  | zero => exact ⟨0,fun _ e => by omega⟩
  | succ r ih =>
    obtain ⟨n,b⟩ := ih
    by_cases e : Allowed a r
    · obtain ⟨v,t,h⟩ := (exact_clock a.width r a.program).mpr e
      refine ⟨n+v.length,fun j lt p => ?_⟩
      by_cases eq : j=r
      · subst j
        exact ⟨v.length,by omega,t,v,rfl,h⟩
      obtain ⟨u,l,s,w⟩ := b j (by omega) p
      exact ⟨u,by omega,s,w⟩
    refine ⟨n,fun j lt p => b j ?_ p⟩
    have q : j ≠ r := fun z => e (z ▸ p)
    omega

theorem eventual (a : Request) : ∃ N, ∀ t, N ≤ t → (Free a t ↔ Allowed a t) := by
  obtain ⟨N,b⟩ := finite_bound a (2^a.width)
  refine ⟨N,fun t lt => ⟨necessary,fun h => ?_⟩⟩
  have z : Allowed a (t % 2^a.width) := by
    unfold Allowed modulus
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bound a.width))]
    exact h
  obtain ⟨u,l,s,w⟩ := b _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) z
  rw [Nat.mod_mod] at s
  exact w.later (by omega) s.symm

theorem eventual_list (jobs : List Request) :
    ∃ N, ∀ t, N ≤ t → ((∀ a, a ∈ jobs → Free a t) ↔ (∀ a, a ∈ jobs → Allowed a t)) := by
  induction jobs with
  | nil => exact ⟨0,by simp⟩
  | cons a jobs ih =>
    obtain ⟨u,e⟩ := eventual a
    obtain ⟨v,g⟩ := ih
    refine ⟨u+v,fun t l => ?_⟩
    simp only [List.forall_mem_cons,e t (by omega),g t (by omega)]

def Compatible (jobs : List Request) (L : Nat) := ∀ a, a ∈ jobs → Allowed a L

theorem compatible_iff (jobs : List Request) :
    (∃ t, ∀ a, a ∈ jobs → Free a t) ↔ ∃ L, Compatible jobs L := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,fun a e => necessary (h a e)⟩
  rintro ⟨L,p⟩
  obtain ⟨N,b⟩ := eventual_list jobs
  let t := L+2^(span jobs)*N
  have le : N ≤ t := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.le_add_left _ _)
  refine ⟨t,(b t le).mpr (fun a ha => ?_)⟩
  have u : t % 2^(span jobs) = L % 2^(span jobs) := by simp [t]
  exact (restrict_mod u (Nat.le_trans (bound _) (within ha))).trans (p a ha)

/-- Given transitivity, checking congruences is enough for
simultaneous readout on independent physical strips. -/
theorem synchronous_iff (tr : Transitive) (jobs : List Request) :
    (∃ t, ∀ a, a ∈ jobs → Runs a t) ↔ ∃ L, Compatible jobs L :=
  (common_iff tr jobs).trans (compatible_iff jobs)

end Rule30.Transit.Clock
