import Rule30.TrackQuorumDFAStream
import Rule30.TrackHeartbeatExternal

/-! A finite-state prediction that errs only near sparse clock dates
would force periodicity outside slightly wider clock windows. This is
independent of the number of states and of the particular predictor. -/
namespace Rule30.TrackQuorum.DFA.Predict
open TrackHeartbeat
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {pool : List α} {n d : Nat}

def period : Nat → Nat
  | 0 => 1
  | n+1 => period n * (n+1)

theorem positive (n : Nat) : 0<period n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem multiple (l : 0<d) (a : d≤n) : ∃k,period n=d*k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases w : d=n+1
    · exact ⟨period n,by rw [w,period,Nat.mul_comm]⟩
    obtain ⟨k,h⟩ := ih (by omega)
    exact ⟨k*(n+1),by rw [period,h,Nat.mul_assoc]⟩

theorem duplicate (f : Nat → α) (l : pool.length≤n) (a : ∀t,t≤n → f t∈pool) :
    ∃i j,i<j ∧ j≤n ∧ f i=f j := by
  classical
  induction n generalizing pool f with
  | zero =>
    have := List.length_pos_of_mem (a 0 (by omega))
    omega
  | succ n ih =>
    by_cases g : ∃t,t≤n ∧ f 0=f (t+1)
    · obtain ⟨t,h,e⟩ := g
      exact ⟨0,t+1,by omega,by omega,e⟩
    have b : (pool.erase (f 0)).length≤n := by
      rw [List.length_erase_of_mem (a 0 (by omega))]
      omega
    obtain ⟨i,j,c,e,r⟩ := ih (fun k => f (k+1)) b fun t h =>
      (List.mem_erase_of_ne (fun p : f (t+1)=f 0 => g ⟨t,h,p.symm⟩)).mpr (a _ (by omega))
    exact ⟨i+1,j+1,by omega,by omega,r⟩

variable {M : Reader α} {q : α} {f : Nat → Bool} {g : α → Bool}
variable {x : Row} {i : Int} {clock : Nat → Nat}

def Bounded (M : Reader α) (q : α) (f : Nat → Bool) (pool : List α) :=
  ∀t,state M q f t∈pool

def Right (M : Reader α) (q : α) (f : Nat → Bool) (g : α → Bool) (t : Nat) :=
  g (state M q f t)=f t

theorem localRepeat (l : pool.length≤n) (a : Bounded M q f pool) (t : Nat) (u : n≤t)
    (e : ∀k,t-n≤k → k≤t+period n → Right M q f g k) : f (t+period n)=f t := by
  obtain ⟨r,s,b,c,h⟩ := duplicate (fun k => state M q f (t-n+k)) l (fun k _ => a _)
  let start := t-n+r
  let gap := s-r
  have pos : 0<gap := by unfold gap;omega
  have bound : gap≤n := by unfold gap;omega
  have low : t-n≤start := by unfold start;omega
  have top : start≤t := by unfold start;omega
  have first : state M q f start=state M q f (start+gap) := by
    rw [show start+gap=t-n+s by unfold start gap;omega]
    exact h
  have repeatState (k : Nat) (y : start+k+gap≤t+period n) :
      state M q f (start+k)=state M q f (start+k+gap) := by
    induction k with
    | zero => exact first
    | succ k ih =>
      have m := ih (by omega)
      rw [show start+(k+1)=start+k+1 by omega,show start+k+1+gap=start+k+gap+1 by omega,
        state,state,←e (start+k) (by omega) (by omega),
        ←e (start+k+gap) (by omega) (by omega),m]
  have advance (j : Nat) (y : gap*j≤period n) : f (t+gap*j)=f t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ] at y ⊢
      have m := repeatState (t+gap*j-start) (by omega)
      rw [show start+(t+gap*j-start)=t+gap*j by omega] at m
      rw [←ih (by omega),←e (t+gap*j) (by omega) (by omega),
        ←e (t+(gap*j+gap)) (by omega) (by omega),←Nat.add_assoc,m]
  obtain ⟨k,m⟩ := multiple pos bound
  rw [m]
  exact advance k (by omega)

theorem carries (a : Bounded M q (fun t => run x t i) pool)
    (m : Ordered clock) (s : Sparse clock) (W T : Nat)
    (e : ∀t,T≤t → ¬Near clock t W → Right M q (fun u => run x u i) g t) :
    Carries x i := by
  classical
  let n := pool.length
  refine ⟨clock,period n,W+n+period n,T+n,m,s,positive n,fun t l h => ?_⟩
  apply Classical.byContradiction
  intro y
  apply h
  apply localRepeat (n:=n) (g:=g) (Nat.le_refl pool.length) a t (by omega)
  intro k d v
  apply e k (by omega)
  rintro ⟨j,r,z⟩
  exact y ⟨j,by omega,by omega⟩

theorem errors (h : ¬Carries x i) (a : Bounded M q (fun t => run x t i) pool)
    (g : α → Bool) (m : Ordered clock) (s : Sparse clock) (W T : Nat) :
    ∃t,T≤t ∧ ¬Near clock t W ∧ g (state M q (fun u => run x u i) t)≠run x t i := by
  classical
  apply Classical.byContradiction
  intro e
  exact h (carries (g:=g) a m s W T fun t l b =>
    Classical.byContradiction fun v => e ⟨t,l,b,v⟩)

end Rule30.TrackQuorum.DFA.Predict
