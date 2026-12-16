import Rule30.DrumEastLampDouble

/-! Two input-dependent instructions are necessary for some table
pairs. The lower bound allows arbitrary common pre- and postprocessing
on the four states. It only requires that a single input-dependent step
cannot change its first output coordinate when the input is changed. -/
namespace Rule30.DrumEast.Lamp.Branch.Double
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev Ops := Bool → Nat → Pair → Pair

def route (p : Ops) (d : Bool) : Nat → Pair → Pair
  | 0 => id
  | n+1 => fun q => p d n (route p d n q)

def usesTwo (p : Ops) (n : Nat) := ∃i j,i<n ∧ j<n ∧ p false i≠p true i ∧
  p false j≠p true j ∧ i≠j

theorem common (p : Ops) (n : Nat) (e : ∀i,i<n → p false i=p true i) :
    route p false n=route p true n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [route,route,e n (by omega),ih (fun i h => e i (by omega))]

/-- With at most one read, the two results on any state q pass through
the same column of a fixed two-by-two decoder R. -/
theorem factor (p : Ops) (n : Nat) (g : ∀i q,(p false i q).1=(p true i q).1)
    (h : ¬usesTwo p n) :
    ∃ (m : Pair → Bool) (u : Bool → Pair → Bool) (R : Pair → Pair),
      ∀d q,route p d n q=R (m q,u d q) := by
  induction n with
  | zero => exact ⟨Prod.fst,fun _ => Prod.snd,id,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases l : p false n=p true n
    · have prev : ¬usesTwo p n := by
        rintro ⟨i,j,x,y,e,f,t⟩
        exact h ⟨i,j,by omega,by omega,e,f,t⟩
      obtain ⟨m,u,R,r⟩ := ih prev
      refine ⟨m,u,fun q => p true n (R q),?_⟩
      intro d q
      cases d
      · simp only [route,l,r]
      simp only [route,r]
    have c := common p n (by
      intro i hi
      apply Classical.byContradiction
      intro v
      exact h ⟨i,n,by omega,by omega,v,l,by omega⟩)
    refine ⟨fun q => (p false n (route p false n q)).1,
      fun d q => (route p d (n+1) q).2,id,?_⟩
    intro d q
    cases d
    · rfl
    apply Prod.ext
    · dsimp only [id]
      rw [route,c,g]
    rfl

private theorem overlap (R : Pair → Pair) (x a b c : Bool) :
    R (x,a)=R (x,b) ∨ R (x,b)=R (x,c) ∨ R (x,c)=R (x,a) := by
  cases a <;> cases b <;> cases c <;> simp

/-- The high branch has a three-cycle 00 → 01 → 10 → 00.
The low branch is the identity. Both are reversible. -/
def cycle : Transition := fun d a b => if d then (b,a==b) else (a,b)

theorem necessary (p : Ops) (n : Nat) (g : ∀i q,(p false i q).1=(p true i q).1)
    (h : ∀d q,route p d n q=cycle d q.1 q.2) : usesTwo p n := by
  apply Classical.byContradiction
  intro v
  obtain ⟨m,u,R,r⟩ := factor p n g v
  have e (d : Bool) (q : Pair) : R (m q,u d q)=cycle d q.1 q.2 :=
    (r d q).symm.trans (h d q)
  let a : Pair := (false,false)
  let b : Pair := (false,true)
  let c : Pair := (true,false)
  have ab : m a≠m b := by
    intro i
    have t := overlap R (m a) (u false a) (u true a) (u true b)
    rw [e,e,i,e] at t
    simp [cycle,a,b] at t
  have bc : m b≠m c := by
    intro i
    have t := overlap R (m b) (u false b) (u true b) (u true c)
    rw [e,e,i,e] at t
    simp [cycle,b,c] at t
  have ca : m c≠m a := by
    intro i
    have t := overlap R (m c) (u false c) (u true c) (u true a)
    rw [e,e,i,e] at t
    simp [cycle,c,a] at t
  exact (show ∀x y z : Bool,x≠y → y≠z → z≠x → False by decide) _ _ _ ab bc ca

def ops (f : Transition) : Ops :=
  fun d i => step (code f d i).1 (code f d i).2

theorem produced (f : Transition) (d : Bool) (q : Pair) :
    route (ops f) d 9 q=f d q.1 q.2 := by
  have e (i : Nat) : route (ops f) d i q=state (code f d) q.1 q.2 i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [route,ih,state,ops]
  rw [e]
  exact transition (j:=0) (f:=f) (d:=d) (p:=code f d) (fun i _ => by rw [Nat.zero_add]) _ _

theorem fixed (f : Transition) (i : Nat) (h : ops f false i≠ops f true i) :
    i=2 ∨ i=5 := by
  apply (dependence f i).mp
  intro l
  apply h
  rw [ops,ops,l]

theorem sharp : ops cycle false 2≠ops cycle true 2 ∧ ops cycle false 5≠ops cycle true 5 := by
  obtain ⟨i,j,_,_,u,v,l⟩ := necessary (ops cycle) 9 (fun _ _ => rfl) (produced cycle)
  rcases fixed cycle i u with rfl|rfl <;> rcases fixed cycle j v with rfl|rfl
  · contradiction
  · exact ⟨u,v⟩
  · exact ⟨v,u⟩
  contradiction

end Rule30.DrumEast.Lamp.Branch.Double
