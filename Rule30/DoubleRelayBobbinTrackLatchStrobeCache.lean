import Rule30.DoubleRelayBobbinTrackLatchStrobeAdvance

/-! One retained timestamp and a parser. Replace the timestamp on
a successful parse, including a full twenty-symbol result. Arbitrarily
many timestamps can be lost without any notification to the parser. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Cache
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (strobes)
set_option Elab.async false

def held (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 =>
    let x := held f i
    if (decode (f (i+1)-x)).isSome then f (i+1) else x

def hits (f : Nat → Nat) (i : Nat) := classify (f (i+1)-held f i)

variable {p : CTS.Program} {w : Word} {r : Nat → Nat} {i j : Nat}

theorem distance (b : ∀i,r i<r (i+1)) (l : j≤i) : r j+(i-j)≤r i := by
  have e := Interval.grows b j (i-j)
  rw [Nat.add_sub_of_le l] at e
  exact e

theorem compare (p : CTS.Program) (w : Word) (b : ∀i,r i<r (i+1)) (a e : Nat) (d : j≤i) :
    received p w r a e (i+1)-received p w r a e j=
      2^e*(strobes p w (r (i+1))-strobes p w (r j)) := by
  obtain ⟨u,f⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le d)
  have g := interval p w b a e j u
  rw [←f] at g
  exact g

theorem below (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat) (d : j≤i)
    (g : ¬(decode (received p w r a e (i+1)-received p w r a e j)).isSome=true) :
    r (i+1)<r j+20 := by
  apply Nat.lt_of_not_ge
  intro h
  rw [compare p w b a e d,long live h] at g
  exact g rfl

theorem bound (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    ∃j,j≤i ∧ r i<r j+20 ∧ held (received p w r a e) i=received p w r a e j := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by omega,rfl⟩
  | succ i ih =>
    obtain ⟨j,d,_,u⟩ := ih
    rw [held,u]
    split
    · exact ⟨i+1,Nat.le_refl _,by omega,rfl⟩
    rename_i g
    exact ⟨j,by omega,below live b a e d g,rfl⟩

theorem update (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat) (d : j≤i)
    (u : held (received p w r a e) i=received p w r a e j) :
    ∃k,i≤k ∧ k<i+20 ∧ held (received p w r a e) k=received p w r a e j ∧
      (decode (received p w r a e (k+1)-received p w r a e j)).isSome=true := by
  let f := received p w r a e
  apply Classical.byContradiction
  intro g
  have step (n : Nat) (l : n≤20) :
      held f (i+n)=f j ∧ (n=0 ∨ r (i+n)<r j+20) := by
    induction n with
    | zero => exact ⟨u,Or.inl rfl⟩
    | succ n ih =>
      have z := (ih (by omega)).1
      have v : ¬(decode (f (i+n+1)-f j)).isSome=true :=
        fun h => g ⟨i+n,by omega,by omega,z,h⟩
      rw [←Nat.add_assoc,held,z,if_neg v]
      exact ⟨rfl,Or.inr (below live b a e (by omega : j≤i+n) v)⟩
  have := (step 20 (by decide)).2
  have := Interval.grows b i 20
  have := Missing.ordered b _ _ d
  omega

variable {P v : Word} {H : Prop}

theorem sound (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i : Nat)
    (d : hits (received (table P) (Weave.input v) r a e) i=true) : H := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  obtain ⟨j,l,_,u⟩ := bound live b a e i
  rw [hits,u,classified] at d
  exact (any_pair h b a e).mp ⟨j,i+1,by omega,d⟩

theorem progress (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) (d : j≤i)
    (s : Interval.terminal (line (table P) (Weave.input v) (r j)))
    (t : Interval.terminal (line (table P) (Weave.input v) (r (i+1))))
    (u : held (received (table P) (Weave.input v) r a e) i=
       received (table P) (Weave.input v) r a e j)
    (g : (decode (received (table P) (Weave.input v) r a e (i+1)-
       received (table P) (Weave.input v) r a e j)).isSome=true) :
    hits (received (table P) (Weave.input v) r a e) i=true ∨
      r j+19=r (i+1) ∧ High (initial P v) (r (i+1)) := by
  rw [compare _ _ b a e d] at g
  have d' := Nat.lt_of_le_of_lt (Missing.ordered b _ _ d) (b i)
  have x := nineteen h d' e t g
  rw [hits,u,classified]
  obtain ⟨n,f⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le d)
  have z := exact_hit h b a e j n (by omega)
  rw [←f] at z
  rw [z,and_iff_left s,Enough]
  by_cases l : r j+20≤r (i+1)
  · exact Or.inl (Or.inl l)
  have y : r j+19=r (i+1) := by omega
  by_cases q : (line (table P) (Weave.input v) (r (i+1))).headD false=false
  · exact Or.inl (Or.inr ⟨y,q⟩)
  refine Or.inr ⟨y,?_⟩
  change (line (table P) (Weave.input v) (r (i+1))).head?=some true
  cases z : (line (table P) (Weave.input v) (r (i+1))) <;> simp [z] at q ⊢
  exact q

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Cache
