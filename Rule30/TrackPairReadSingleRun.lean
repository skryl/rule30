import Rule30.TrackPairReadSingleResult

/-! Tracking the last high, its eligibility and the trailing zeros.
The proofs in this file hold on every bit stream. -/
namespace Rule30.TrackPairRead.Single.Reader
set_option Elab.async false
set_option maxHeartbeats 2200000

variable (f : Nat → Bool)

def zeros : Nat → Nat
  | 0 => 0
  | t+1 => if f t then 0 else zeros t+1

def ready : Nat → Bool
  | 0 => false
  | t+1 => if f t then decide (2≤zeros f t) else ready t

def stop (v : Nat) :=
  f v && ready f v && decide (32≤zeros f v ∧ zeros f v%2=0)

def last : Nat → Bool
  | 0 => false
  | t+1 => if f t then stop f t else last t

theorem low (t n : Nat) : n≤zeros f t ↔
    n≤t ∧ ∀j,t-n≤j → j<t → f j=false := by
  induction t generalizing n with
  | zero => simp [zeros]
  | succ t ih =>
    cases n with
    | zero => simp;intros;omega
    | succ n =>
      rw [zeros]
      cases h : f t with
      | true =>
        simp only [if_true]
        exact ⟨fun a => by omega,fun ⟨a,b⟩ => by
          have := b t (by omega) (by omega);rw [h] at this;contradiction⟩
      | false =>
        simp only [Bool.false_eq_true,if_false,Nat.succ_le_succ_iff,ih]
        constructor
        · rintro ⟨a,b⟩
          refine ⟨a,fun j u v => ?_⟩
          by_cases k : j=t
          · rwa [k]
          exact b _ (by omega) (by omega)
        exact fun ⟨a,b⟩ => ⟨a,fun j l u => b j (by omega) (by omega)⟩

theorem preceding (u : Nat) :
    2≤zeros f u ↔ 2≤u ∧ f (u-2)=false ∧ f (u-1)=false := by
  rw [low]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b _ (by omega) (by omega),b _ (by omega) (by omega)⟩,
    fun ⟨a,b,c⟩ => ⟨a,fun j l r => by
      rcases (show j=u-2 ∨ j=u-1 by omega) with k|k <;> rwa [k]⟩⟩

theorem eligible (v : Nat) :
    ready f v=true ↔ ∃u,u<v ∧ f u=true ∧ 2≤zeros f u ∧
      (∀j,u<j → j<v → f j=false) ∧ zeros f v=v-u-1 := by
  induction v with
  | zero => simp [ready]
  | succ t ih =>
    rw [ready,zeros]
    cases a : f t with
    | false =>
      simp only [Bool.false_eq_true,if_false,ih]
      constructor
      · rintro ⟨u,g,h,p,l,r⟩
        refine ⟨u,by omega,h,p,fun j k b => ?_,by omega⟩
        by_cases e : j=t
        · rwa [e]
        exact l j k (by omega)
      rintro ⟨u,g,h,p,l,r⟩
      have d : u≠t := by intro e;subst u;rw [a] at h;contradiction
      exact ⟨u,by omega,h,p,fun j k b => l _ k (by omega),by omega⟩
    | true =>
      simp only [if_true,decide_eq_true_eq]
      refine ⟨fun b => ⟨t,by omega,a,b,fun _ _ _ => by omega,by omega⟩,?_⟩
      rintro ⟨u,g,h,p,l,r⟩
      by_cases k : u=t
      · rwa [←k]
      have := l t (by omega) (by omega)
      rw [a] at this;contradiction

theorem length {u v : Nat} (l : u<v) (b : f u=true)
    (a : ∀t,u<t → t<v → f t=false) : zeros f v=v-u-1 := by
  have k : v-u-1≤zeros f v := (low ..).mpr ⟨by omega,fun t g h => a _ (by omega) h⟩
  by_cases d : v-u≤zeros f v
  · have z := ((low ..).mp d).2 u (by omega) l
    rw [b] at z;contradiction
  omega

theorem ended (v : Nat) :
    report f v ↔ stop f v=true ∧ f (v+1)=false ∧ f (v+2)=false := by
  simp only [stop,Bool.and_eq_true,eligible,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,_,_,g,h,l⟩,u,⟨a,b,c,d,_,_⟩,k,r,q⟩
    have n := length f (by omega : u<v) d q
    exact ⟨⟨⟨g,u,by omega,d,(preceding ..).mpr ⟨a,b,c⟩,q,n⟩,by omega⟩,h,l⟩
  rintro ⟨⟨⟨g,u,k,d,p,q,n⟩,y⟩,h,l⟩
  obtain ⟨a,b,c⟩ := (preceding ..).mp p
  exact ⟨⟨by omega,q _ (by omega) (by omega),q _ (by omega) (by omega),g,h,l⟩,
    u,⟨a,b,c,d,q _ (by omega) (by omega),q _ (by omega) (by omega)⟩,by omega,by omega,q⟩

end Rule30.TrackPairRead.Single.Reader
