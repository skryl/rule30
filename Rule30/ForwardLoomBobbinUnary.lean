import Rule30.ForwardLoomBobbinTriangle

/-! Command dates with a high phase-two head form a nonregular
unary language. Every pair of prefixes is distinguishable. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Triangle
open HiddenTile.Ivy.Fifo (Word line)

def event (t : Nat) := t%5=2 ∧ tip (line source seed t)=true

theorem within (w : Word) (m k : Nat) (l : k<5*(m+1)) :
    (k%5=3 ∧ (copies Y m ++ w)[k]?.getD false=true) ↔
      k=5*m+3 ∧ w[3]?.getD false=true := by
  induction m generalizing k with
  | zero =>
    by_cases a : k%5=3
    · rw [show k=3 by omega];exact and_congr (by decide) Iff.rfl
    exact iff_of_false (fun h=>a h.1) (fun h=>a (by rw [h.1]))
  | succ m ih =>
    by_cases e : k<5
    · apply iff_of_false _ (fun h=>by omega)
      rintro ⟨a,b⟩
      rw [show k=3 by omega] at b
      contradiction
    rw [copies,List.append_assoc,List.getElem?_append_right (by change 5≤k;omega)]
    change (k%5=3 ∧ (copies Y m ++ w)[k-5]?.getD false=true) ↔ _
    rw [show k%5=(k-5)%5 by omega,ih _ (by omega)]
    exact and_congr (by omega) Iff.rfl

theorem segment {t m : Nat} {w : Word} (g : t%5=4)
    (v : w=X ∨ w=P ∨ w=Z) (h : line source seed t=copies Y m++w)
    (u : Nat) (l : t≤u) (r : u<t+5*(m+1)) :
    event u ↔ u=t+5*m+3 ∧ w=Z := by
  have a : w.length=5 := by rcases v with rfl|rfl|rfl <;> rfl
  have b := (offset _ _ [] _ (u-t) (h.trans (List.append_nil _).symm)
    (by rw [List.length_append,a,copies.length];change u-t<5*m+5;omega)).2
  rw [Nat.add_sub_of_le l] at b
  rw [event,b,show u%5=2 ↔ (u-t)%5=3 by omega,within _ _ _ (by omega)]
  apply and_congr (by omega)
  rcases v with rfl|rfl|rfl <;> decide

theorem between (m t : Nat) (l : base m≤t) (r : t<base (m+1)) :
    event t ↔ t+2=base (m+1) := by
  have a := (clock m).1
  rw [next] at r ⊢
  by_cases b : t<base m+5*(m+1)
  · rw [segment a (Or.inl rfl) (sweep1 m) t l b]
    exact iff_of_false (fun h=>(by decide : X≠Z) h.2) (by omega)
  by_cases c : t<base m+10*(m+1)
  · rw [segment (by omega) (Or.inr (Or.inl rfl)) (sweep2 m) t (by omega) (by omega)]
    exact iff_of_false (fun h=>(by decide : P≠Z) h.2) (by omega)
  rw [segment (by omega) (Or.inr (Or.inr rfl)) (sweep3 m) t (by omega) (by omega)]
  rw [and_iff_left rfl];omega

theorem cover (t : Nat) (l : 9≤t) : ∃m,base m≤t ∧ t<base (m+1) := by
  have f (i : Nat) (a : t<base i) : ∃m,base m≤t ∧ t<base (m+1) := by
    induction i with
    | zero => change t<9 at a;omega
    | succ i ih =>
      by_cases b : base i≤t
      · exact ⟨_,b,a⟩
      exact ih (by omega)
  exact f t (by have := (clock t).2;omega)

theorem dates (t : Nat) :
    event t ↔ t=2 ∨ ∃n,0<n ∧ 2*t=14+15*n*(n+1) := by
  constructor
  · intro h
    by_cases a : t<9
    · left
      have q := h.1
      have b : t=2 ∨ t=7 := by omega
      rcases b with rfl|rfl
      · rfl
      have e := h.2
      contradiction
    obtain ⟨m,l,r⟩ := cover t (by omega)
    have e := (between _ _ l r).mp h
    right
    exact ⟨m+1,by omega,by have := index (m+1);omega⟩
  rintro (rfl|⟨_|m,l,e⟩)
  · exact ⟨rfl,rfl⟩
  · contradiction
  have q := index (m+1)
  have a : t+2=base (m+1) := by omega
  exact (between m t (by rw [next] at a;omega) (by omega)).mpr a

theorem distinguish (i j : Nat) (l : i<j) :
    ∃k,event (i+k) ∧ ¬event (j+k) := by
  let k := base (j+1)-2-i
  have a := (clock (j+1)).2
  have e : i+k+2=base (j+1) := by unfold k;omega
  have b := next j
  refine ⟨k,(between j _ (by omega) (by omega)).mpr e,?_⟩
  by_cases c : j+k<base (j+1)
  · rw [between j _ (by omega) c];omega
  have g := next (j+1)
  rw [between (j+1) _ (by omega) (by omega)]
  omega

theorem unbounded {α : Type} (f : α → α) (s : Nat → α) (readout : α → Prop)
    (update : ∀n,s (n+1)=f (s n)) (ok : ∀n,readout (s n) ↔ event n) :
    ∀i j,i<j → s i≠s j := by
  intro i j l e
  have a (k : Nat) : s (i+k)=s (j+k) := by
    induction k with
    | zero => exact e
    | succ k ih => rw [Nat.add_succ,Nat.add_succ,update,update,ih]
  obtain ⟨k,v,h⟩ := distinguish i j l
  apply h
  rw [←ok,←a,ok]
  exact v

end Rule30.ForwardLoom.Bobbin.Fifo.Triangle
