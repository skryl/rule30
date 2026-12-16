import Rule30.TrackQuorumRanks

/-! A lower bound for a binary, clockless detector on independent
observations. Before a first possible report the state of a
two-state detector can depend on at most one observation. Hence
a first report can test at most two independent coordinates.
There is no independence assumption on repetitions of a coordinate. -/
namespace Rule30.TrackQuorum.TwoState
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

structure Machine where
  initial : Bool
  step : Bool → Bool → Bool
  output : Bool → Bool → Bool

variable {α : Type}

def state (m : Machine) (f : α → Nat → Bool) (x : α) : Nat → Bool
  | 0 => m.initial
  | t+1 => m.step (state m f x t) (f x t)

def hit (m : Machine) (f : α → Nat → Bool) (x : α) (t : Nat) :=
  m.output (state m f x t) (f x t)

def Unary (e : α → Nat → Bool) (v : α → Bool) :=
  ∃i,∀x y,e x i=e y i → v x=v y

def Mixed (e : α → Nat → Bool) :=
  ∀i j,i≠j → ∀x y,∃z,e z i=e x i ∧ e z j=e y j

def Reads (e f : α → Nat → Bool) := ∀t,Unary e (fun x => f x t)

variable {m : Machine} {e f : α → Nat → Bool}

theorem constant {v : α → Bool} {b : Bool} (h : ¬∃x,v x=b) (x y : α) : v x=v y := by
  have a : v x≠b := fun q => h ⟨x,q⟩
  have c : v y≠b := fun q => h ⟨y,q⟩
  exact (Bool.eq_not_of_ne a).trans (Bool.eq_not_of_ne c).symm

theorem transition (mix : Mixed e) {v w : α → Bool}
    (u : Unary e v) (r : Unary e w) (live : ∃s b,m.output s b=true)
    (quiet : ∀x,m.output (v x) (w x)=false) :
    Unary e (fun x => m.step (v x) (w x)) := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := r
  obtain ⟨s,b,h⟩ := live
  by_cases eq : i=j
  · subst j
    exact ⟨i,fun x y l => by dsimp only;rw [p x y l,q x y l]⟩
  by_cases a : ∃x,v x=s
  · by_cases c : ∃y,w y=b
    · obtain ⟨x,l⟩ := a
      obtain ⟨y,k⟩ := c
      obtain ⟨z,f,g⟩ := mix i j eq x y
      have e := quiet z
      rw [p z x f,q z y g,l,k,h] at e
      contradiction
    exact ⟨i,fun x y l => by dsimp only;rw [p x y l,constant c x y]⟩
  exact ⟨j,fun x y l => by dsimp only;rw [constant a x y,q x y l]⟩

theorem before (mix : Mixed e) (r : Reads e f) (live : ∃s b,m.output s b=true)
    (t : Nat) (quiet : ∀x,∀u,u<t → hit m f x u=false) :
    Unary e (fun x => state m f x t) := by
  induction t with
  | zero => exact ⟨0,fun _ _ _ => rfl⟩
  | succ t ih =>
    exact transition mix (ih (fun x u l => quiet x u (by omega))) (r t) live
      (fun x => quiet x t (by omega))

theorem earliest (s : Nat) (g : ∃y,hit m f y s=true) :
    ∃v,v≤s ∧ (∃y,hit m f y v=true) ∧ ∀y,∀j,j<v → hit m f y j=false := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases a : ∃v,v<s ∧ ∃y,hit m f y v=true
    · obtain ⟨v,d,b⟩ := a
      obtain ⟨w,j,q,k⟩ := ih v d b
      exact ⟨w,by omega,q,k⟩
    exact ⟨s,by omega,g,fun y j d => Bool.eq_false_iff.mpr (fun r => a ⟨j,d,y,r⟩)⟩

theorem collision (mix : Mixed e) (r : Reads e f) (x : α) (different : α → Prop)
    (free : ∀w i j,∃y,different y ∧ e y i=e w i ∧ e y j=e w j)
    (t : Nat) (h : hit m f x t=true) :
    ∃y,different y ∧ ∃u,u≤t ∧ hit m f y u=true := by
  obtain ⟨v,k,⟨w,b⟩,quiet⟩ := earliest (m:=m) (f:=f) t ⟨x,h⟩
  obtain ⟨i,a⟩ := before mix r (m:=m) ⟨_,_,b⟩ v quiet
  obtain ⟨j,d⟩ := r v
  obtain ⟨y,l,n,g⟩ := free w i j
  refine ⟨y,l,v,k,?_⟩
  dsimp only at a d
  rw [hit,a y w n,d y w g]
  exact b

open Rotor.Front.Pair.Compass.Queue (Panel)

theorem mix (q : Panel) (d : Nat → Nat) : Mixed (Phase.sample q d) := by
  intro i j l x y
  let f := fun k => if k=i then Phase.sample q d x i else Phase.sample q d y j
  obtain ⟨s,_,a⟩ := Phase.complete q d f (i+j+1)
  exact ⟨s,(a i (by omega)).trans (if_pos rfl),(a j (by omega)).trans (if_neg (Ne.symm l))⟩

theorem obstruction (q : Panel) (d : Nat → Nat) {m : Machine} {f : Nat → Nat → Bool}
    (r : Reads (Phase.sample q d) f) (k s t : Nat) (l : 3≤k) (h : hit m f s t=true) :
    ∃u,u%2^k≠s%2^k ∧ ∃v,v≤t ∧ hit m f u v=true := by
  apply collision (mix q d) r s _ _ t h
  intro w i j
  by_cases a : w%2^k=s%2^k
  · have p : ∃b : Nat,b<k ∧ b≠i ∧ b≠j := by
      apply Classical.byContradiction
      intro e
      have g (u : Nat) (l : u<k) : u=i ∨ u=j := by
        by_cases c : u=i
        · exact .inl c
        exact .inr (Classical.byContradiction fun v => e ⟨u,l,c,v⟩)
      have := g 0 (by omega)
      have := g 1 (by omega)
      have := g 2 (by omega)
      omega
    obtain ⟨b,u,v,z⟩ := p
    obtain ⟨y,g,c⟩ := Phase.missing q d (i+j+1) k b w u
    exact ⟨y,fun f => g (f.trans a.symm),c i (by omega) (Ne.symm v),c j (by omega) (Ne.symm z)⟩
  exact ⟨w,a,rfl,rfl⟩

end Rule30.TrackQuorum.TwoState
