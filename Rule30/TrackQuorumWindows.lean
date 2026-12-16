import Rule30.TrackQuorumPair

/-! Every sufficiently large looping input visits at least three of
the four assignments at any two observations with distinct causal
rays. Classify the remaining nonempty candidate alarms for consecutive
samples in space or in time. No claim of soundness for the survivors. -/
namespace Rule30.TrackQuorum
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

def Seen (u v : Point) (x : Row) (cut : Nat) (a b : Bool) :=
  ∃t,cut≤t ∧ u.read x t=a ∧ v.read x t=b

def Rich (u v : Point) (x : Row) (cut : Nat) :=
  ∀a b c d,¬Seen u v x cut a b → ¬Seen u v x cut c d → a=c ∧ b=d

variable {u v : Point} {F : PairTest} {cut : Nat}

theorem loopEdge (n : Nat) : ∃a,Center.Edge (infinite n) a :=
  ⟨_,edge Track.Fixed.source (Track.Fixed.input loop ⟨0,n,0⟩)⟩

theorem parity (u v : Point) (l : u.ray≠v.ray) (b : Bool) (cut : Nat) :
    ∃N : Nat,∀n,N≤n → ∃t,cut≤t ∧ (u.read (infinite n) t ^^ v.read (infinite n) t)=b := by
  have g : ¬Unique (fun a c => (a ^^ c)==b) := by
    intro r
    have f := r false b true (!b) (by cases b <;> rfl) (by cases b <;> rfl)
    exact Bool.false_ne_true f.1
  obtain ⟨N,z⟩ := pair_false l g cut
  refine ⟨N,fun n h => ?_⟩
  obtain ⟨t,a,e⟩ := (z n h).2
  exact ⟨t,a,beq_iff_eq.mp e⟩

theorem three (l : u.ray≠v.ray) (cut : Nat) :
    ∃N : Nat,∀n,N≤n → ¬Track.Fixed.report (infinite n) ∧ Rich u v (infinite n) cut := by
  obtain ⟨N,g⟩ := parity u v l false cut
  obtain ⟨M,k⟩ := parity u v l true cut
  refine ⟨N+M,fun n h => ⟨never n,?_⟩⟩
  obtain ⟨_,e⟩ := loopEdge n
  intro a b c d x y
  have bit : ∀i j z : Bool,i≠j → z=i ∨ z=j := by decide
  by_cases p : a=c
  · subst c
    obtain ⟨t,f,r⟩ := Point.both e u cut a
    by_cases q : b=d
    · exact ⟨rfl,q⟩
    rcases bit b d (v.read (infinite n) t) q with w | w
    · exact False.elim (x ⟨t,f,r,w⟩)
    exact False.elim (y ⟨t,f,r,w⟩)
  by_cases q : b=d
  · subst d
    obtain ⟨t,f,r⟩ := Point.both e v cut b
    rcases bit a c (u.read (infinite n) t) p with w | w
    · exact False.elim (x ⟨t,f,w,r⟩)
    exact False.elim (y ⟨t,f,w,r⟩)
  have access (z : Bool) : ∃t,cut≤t ∧
      (u.read (infinite n) t ^^ v.read (infinite n) t)=z := by
    cases z
    · exact g n (by omega)
    exact k n (by omega)
  obtain ⟨t,f,r⟩ := access (a ^^ b)
  have dichotomy : ∀a b c d i j : Bool,a≠c → b≠d → (i ^^ j)=(a ^^ b) →
      i=a ∧ j=b ∨ i=c ∧ j=d := by decide
  rcases dichotomy _ _ _ _ _ _ p q r with w | w
  · exact False.elim (x ⟨t,f,w⟩)
  exact False.elim (y ⟨t,f,w⟩)

def Quiet (u v : Point) (F : PairTest) (cut : Nat) :=
  ∀n,¬Heard (pair u v F) cut (infinite n)

theorem Quiet.unique (g : Quiet u v F cut) (l : u.ray≠v.ray) : Unique F := by
  apply Classical.byContradiction
  intro e
  obtain ⟨N,f⟩ := pair_false l e cut
  exact g N (f N (Nat.le_refl _)).2

theorem Unique.single (g : Unique F) {a b : Bool} (e : F a b=true) : Single F a b := by
  intro i j
  exact ⟨fun f => g _ _ _ _ f e,fun ⟨p,q⟩ => by rw [p,q,e]⟩

theorem horizontal (s : Int) (g : Quiet ⟨0,s⟩ ⟨0,s+1⟩ F cut) (e : ∃a b,F a b=true) :
    Single F false false ∨ Single F false true ∨ Single F true false := by
  have r := g.unique (by simp [Point.ray];omega)
  obtain ⟨a,b,w⟩ := e
  have h := r.single w
  cases a <;> cases b
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  obtain ⟨_,y⟩ := loopEdge 0
  obtain ⟨t,l,v,z⟩ := highPair y s cut
  apply False.elim
  apply g 0
  exact ⟨t,l,(h _ _).mpr ⟨v,z⟩⟩

theorem vertical (s : Int) (g : Quiet ⟨0,s⟩ ⟨1,s⟩ F cut) (e : ∃a b,F a b=true) :
    Single F false false ∨ Single F true true := by
  have r := g.unique (by simp [Point.ray];omega)
  obtain ⟨a,b,w⟩ := e
  have h := r.single w
  obtain ⟨_,y⟩ := loopEdge 0
  cases a <;> cases b
  · exact Or.inl h
  · obtain ⟨t,l,v,z⟩ := rises y s cut
    exact False.elim (g 0 ⟨t,l,(h _ _).mpr ⟨v,z⟩⟩)
  · obtain ⟨t,l,v,z⟩ := falls y s cut
    exact False.elim (g 0 ⟨t,l,(h _ _).mpr ⟨v,z⟩⟩)
  exact Or.inr h

end Rule30.TrackQuorum
