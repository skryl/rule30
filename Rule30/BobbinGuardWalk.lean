import Rule30.CompassQueueBinaryPath

/-! A restart at any admitted phase-zero tape has a deterministic
continuation for its complete lifetime. The strobe clock, table,
reader and moving coordinates all stay fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config initial next halted)
open Queue.Fast (Clock shape raw)
open Queue.Binary (State Move Loaded age parse capacity)
open Queue.Flare.Focus.Path (state live successor)
set_option Elab.async false

def Walk (c : Clock) (p : Program) (n : Nat) : Nat → Nat → Prop
  | 0,m => m=n
  | i+1,m => ∃ z d,Walk c p n i z ∧ Move c (shape p) (c.row z) d ∧ m=z+d

def Dead (c : Clock) (p : Program) (n : Nat) :=
  ∃ i m,Walk c p n i m ∧ ¬∃ d,Move c (shape p) (c.row m) d

variable {c : Clock} {p : Program} {n i k m l : Nat} {v : Word}

theorem initialState (h : k%p.size=0) (e : c.E+n=age k v)
    (g : v.length≤capacity c (raw p).length k) : State c (initial p v) n := by
  refine ⟨k,?_,e,g⟩
  apply Fin.ext
  simp [initial,Queue.phase,h]

theorem late (c : Clock) (p : Program) (v : Word) (K : Nat)
    (q : 2≤(raw p).length) :
    ∃ k n,K<k ∧ K<n ∧ k%p.size=0 ∧ c.E+n=age k v ∧ State c (initial p v) n := by
  let k := p.size*(K+c.E+v.length+1)
  have a : K+c.E+v.length+1≤k := Nat.le_mul_of_pos_left _ p.positive
  have b : k%p.size=0 := Nat.mul_mod_right ..
  have u : k<2^k := Nat.lt_two_pow_self
  have f : 2^k≤age k v := Nat.le_mul_of_pos_right _ (by omega)
  have e : c.E+(age k v-c.E)=age k v := by omega
  refine ⟨k,_,by omega,by omega,b,e,initialState b e ?_⟩
  have := Nat.le_mul_of_pos_right k (by omega : 0<(raw p).length-1)
  unfold capacity
  omega

theorem moveUnique {s : Config p} (t : Loaded c p) (a : State c s n)
    (x : Move c (shape p) (c.row n) m) (y : Move c (shape p) (c.row n) l) :
    m=l := by
  have r := (Queue.Binary.transition c t a).1.mp ⟨_,x⟩
  obtain ⟨k,_,e,g⟩ := a
  cases z : s.tape with
  | nil => exact (r z).elim
  | cons b u =>
    rw [z] at e g
    exact ((Queue.Binary.rawMove c t e g m).mp x).trans
      ((Queue.Binary.rawMove c t e g l).mp y).symm

theorem recorded (t : Loaded c p) (a : State c (initial p v) n) (h : Walk c p n i m) :
    live p v i ∧ State c (state p v i) m ∧ n+i≤m := by
  induction i generalizing m with
  | zero =>
    rw [Walk] at h
    subst m
    exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,a,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨z,d,w,b,rfl⟩ := h
    obtain ⟨g,s,u⟩ := ih w
    obtain ⟨f,q⟩ := Queue.Binary.transition c t s
    obtain ⟨l,r⟩ := q d b
    rw [successor]
    refine ⟨?_,r,by omega⟩
    intro j p
    by_cases e : j=i
    · subst j;exact f.mp ⟨_,b⟩
    exact g j (by omega)

theorem extend (t : Loaded c p) (a : State c (initial p v) n) :
    (∃ m,Walk c p n i m) ↔ live p v i := by
  constructor
  · rintro ⟨m,h⟩
    exact (recorded t a h).1
  intro g
  induction i with
  | zero => exact ⟨n,rfl⟩
  | succ i ih =>
    obtain ⟨z,w⟩ := ih (fun j u => g _ (by omega))
    have s := (recorded t a w).2.1
    obtain ⟨d,h⟩ := (Queue.Binary.transition c t s).1.mpr (g _ (Nat.lt_succ_self _))
    exact ⟨_,z,d,w,h,rfl⟩

theorem walkUnique (t : Loaded c p) (a : State c (initial p v) n)
    (x : Walk c p n i m) (y : Walk c p n i l) : m=l := by
  induction i generalizing m l with
  | zero => exact Eq.trans x (Eq.symm y)
  | succ i ih =>
    obtain ⟨z,d,w,b,rfl⟩ := x
    obtain ⟨z',d',w',b',rfl⟩ := y
    obtain rfl := ih w w'
    rw [moveUnique t (recorded t a w).2.1 b b']

theorem parseWalk (t : Loaded c p) (a : State c (initial p v) n) (h : Walk c p n i m) :
    ∃ k,∀ j u,parse c (raw p).length (c.row m) j u=true ↔
      k=j ∧ u=(state p v i).tape := by
  obtain ⟨k,_,e,g⟩ := (recorded t a h).2.1
  exact ⟨k,Queue.Binary.parsed c e g⟩

theorem firstHalt (z : halted (state p v i)) : ∃ j,live p v j ∧ halted (state p v j) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases u : ∃ j,j<i ∧ halted (state p v j)
    · obtain ⟨j,r,h⟩ := u
      exact ih j r h
    exact ⟨i,fun j r h => u ⟨j,r,h⟩,z⟩

theorem termination (t : Loaded c p) (a : State c (initial p v) n) :
    Dead c p n ↔ ∃ i,halted (state p v i) := by
  constructor
  · rintro ⟨i,m,w,g⟩
    have f := (Queue.Binary.transition c t (recorded t a w).2.1).1
    exact ⟨i,Classical.byContradiction (fun h => g (f.mpr h))⟩
  rintro ⟨i,z⟩
  obtain ⟨j,q,h⟩ := firstHalt z
  obtain ⟨m,w⟩ := (extend t a).mpr q
  exact ⟨_,_,w,fun b => (Queue.Binary.transition c t (recorded t a w).2.1).1.mp b h⟩

end Rule30.ForwardLoom.Bobbin.Guard
