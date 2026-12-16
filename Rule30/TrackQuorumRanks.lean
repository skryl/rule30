import Rule30.TrackQuorumPhase

/-! A different delay may be assigned to every tap. Sampling
each rank once gives triangular coordinates on the strobe phases.
Omitting even one low rank prevents any decision on the other
sampled bits from isolating one phase. -/
namespace Rule30.TrackQuorum.Phase
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def sample (q : Panel) (d : Nat → Nat) (s i : Nat) := bit q i (s+d i)

theorem lower (q : Panel) (d : Nat → Nat) (s n m i : Nat) (l : i<n) :
    sample q d (s+2^n*m) i=sample q d s i := by
  rw [sample,sample,Nat.add_right_comm]
  exact q.periodic _ _ _ _ (q.decreasing l)

theorem change (q : Panel) (d : Nat → Nat) (s n : Nat) :
    sample q d (s+2^n) n=(!sample q d s n) := by
  rw [sample,sample,Nat.add_right_comm,flip]

theorem complete (q : Panel) (d : Nat → Nat) (f : Nat → Bool) (n : Nat) :
    ∃s,s<2^n ∧ ∀i,i<n → sample q d s i=f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨s,a,b⟩ := ih
    rw [Nat.pow_succ]
    by_cases g : sample q d s n=f n
    · refine ⟨s,by omega,fun i h => ?_⟩
      by_cases p : i=n
      · rwa [p]
      exact b i (by omega)
    refine ⟨s+2^n,by omega,fun i h => ?_⟩
    by_cases p : i=n
    · rw [p,change,Bool.eq_not_of_ne g,Bool.not_not]
    rw [←Nat.mul_one (2^n),lower q _ _ _ _ _ (by omega)]
    exact b i (by omega)

theorem unique (q : Panel) (d : Nat → Nat) (n s u : Nat)
    (a : s<2^n) (b : u<2^n) (e : ∀i,i<n → sample q d s i=sample q d u i) : s=u := by
  have ord (r t : Nat) (l : r<t) (p : t<2^n)
      (g : ∀i,i<n → sample q d r i=sample q d t i) : False := by
    let k := Gray.index (t-r-1)
    obtain ⟨m,w⟩ := Gray.boundary (t-r-1)
    have h : t=r+2^k*(2*m+1) := by
      change t-r-1+1=2^k*(2*m+1) at w
      omega
    have klt : k<n := by
      have v := Nat.le_mul_of_pos_right (2^k) (show 0<2*m+1 by omega)
      by_cases l : k<n
      · exact l
      have := Nat.pow_le_pow_right (by decide : 0<2) (show n≤k by omega)
      omega
    have f := g k klt
    unfold sample bit at f
    rw [h,Nat.add_right_comm r,q.stride,decide_eq_true (by omega),Bool.xor_true] at f
    cases v : q.stream (r+d k) (q.tap k) <;> rw [v] at f <;> contradiction
  by_cases z : s=u
  · exact z
  by_cases p : s<u
  · exact False.elim (ord _ _ p b e)
  exact False.elim (ord u s (by omega) a (fun i h => (e i h).symm))

theorem sameMod (q : Panel) (d : Nat → Nat) (n s u : Nat) :
    (∀i,i<n → sample q d s i=sample q d u i) ↔ s%2^n=u%2^n := by
  have eq (r i : Nat) (h : i<n) : sample q d r i=sample q d (r%2^n) i := by
    have v := lower q d (r%2^n) n (r/2^n) i h
    rwa [Nat.mod_add_div] at v
  constructor
  · intro e
    apply unique q d _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i h
    rw [←eq s i h,←eq u i h,e _ h]
  intro a i h
  rw [eq s i h,eq u i h,a]

theorem missing (q : Panel) (d : Nat → Nat) (n j m s : Nat) (l : m<j) :
    ∃u,u%2^j≠s%2^j ∧ ∀i,i<n → i≠m → sample q d u i=sample q d s i := by
  let f := fun i => if i=m then !sample q d s i else sample q d s i
  obtain ⟨u,_,e⟩ := complete q d f (n+j)
  refine ⟨u,?_,fun i h a => (e i (by omega)).trans (if_neg a)⟩
  intro a
  have b := (sameMod q d j u s).mpr a m l
  rw [e _ (by omega),show f m=(!sample q d s m) by simp [f]] at b
  cases w : sample q d s m <;> rw [w] at b <;> contradiction

end Rule30.TrackQuorum.Phase
