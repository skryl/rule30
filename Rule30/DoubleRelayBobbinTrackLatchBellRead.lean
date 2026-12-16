import Rule30.DoubleRelayBobbinTrackLatchBellGap

/-! Pulse selection after any external start uses only actual samples.
Every fourteen consecutive Walker queries contain at least one high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j : Nat}

def Honest (P v : Word) (r : Nat → Nat) := ∀i,Adj (initial P v) (r i) (r (i+1))

def First (P v : Word) (i j : Nat) :=
  i≤j ∧ High (initial P v) j ∧ ∀k,i≤k → k<j → ¬High (initial P v) k

theorem find (h : Emitter P v H) (i : Nat) : ∃j, First P v i j := by
  generalize w : (line (table P) (Weave.input v) i).length=n
  induction n generalizing i with
  | zero =>
    exact False.elim (h.ongoing i (List.length_eq_zero_iff.mp w))
  | succ n ih =>
    obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil
      (show line (table P) (Weave.input v) i≠[] from h.ongoing i)
    cases b
    · have z : ¬High (initial P v) i := by rw [←head,heads,e];simp
      have t := Walker.symbols _ _ _ _ _ e
      rw [Queue.production,if_neg (by decide),List.append_nil] at t
      obtain ⟨j,l,g,a⟩ := ih (i+1) (by rw [t];rw [e,List.length_cons] at w;omega)
      refine ⟨j,by omega,g,?_⟩
      intro k u r
      by_cases y : k=i
      · exact y.symm ▸ z
      exact a k (by omega) r
    exact ⟨i,Nat.le_refl _,(head P v i).mp (by rw [heads,e];rfl),fun _ l r => by omega⟩

theorem bounded (h : Emitter P v H) (i : Nat) : ∃j, First P v i j ∧ j<i+14 := by
  induction i with
  | zero =>
    have z : v≠[] := fun e => h.ongoing 0 ((Weave.empty v).mpr e)
    obtain ⟨j,a,b⟩ := (wordX z).first
    refine ⟨j,⟨Nat.zero_le _,(Timing.cut (initial P v) j (bound a.1)).2.trans a.1,?_⟩,?_⟩
    · intro k _ l g
      have t : k<(initial P v).tape.length := Nat.lt_trans l (bound a.1)
      exact Nat.not_le_of_gt l (a.2 k ((Timing.cut _ k t).2.symm.trans g))
    unfold beginX at b
    omega
  | succ i ih =>
    obtain ⟨j,⟨l,g,a⟩,b⟩ := ih
    by_cases t : i=j
    · subst j
      obtain ⟨k,u,y,r⟩ := find h (i+1)
      have d := legal h (i:=i) (j:=k) ⟨g,y,u,fun z p q => r z p q⟩
      have := d.2.1
      exact ⟨k,⟨u,y,r⟩,by omega⟩
    exact ⟨j,⟨by omega,g,fun k e f => a k (by omega) f⟩,by omega⟩

def seek (f : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if f i then i else seek f (i+1) n

private theorem seek_first (h : Emitter P v H) {n : Nat} (g : First P v i j)
    (l : j≤i+n) : seek (raw P v) i n=j := by
  obtain ⟨e,t,r⟩ := g
  induction n generalizing i with
  | zero => rw [seek];omega
  | succ n ih =>
    rw [seek]
    by_cases a : i=j
    · subst i
      rw [if_pos ((true_raw h j).mpr t)]
    rw [if_neg (fun z => r i (Nat.le_refl _) (by omega) ((true_raw h i).mp z))]
    exact ih (i:=i+1) (by omega) (by omega) (fun k p q => r k (by omega) q)

def select (P v : Word) (i : Nat) := seek (raw P v) i 13

theorem selects (h : Emitter P v H) (i : Nat) :
    First P v i (select P v i) ∧ select P v i<i+14 := by
  obtain ⟨j,g,l⟩ := bounded h i
  rw [select,seek_first h g (by omega)]
  exact ⟨g,l⟩

def indices (P v : Word) (start : Nat) : Nat → Nat
  | 0 => select P v start
  | n+1 => select P v (indices P v start n+1)

theorem honest (h : Emitter P v H) (start : Nat) :
    Honest P v (indices P v start) := by
  intro i
  have y : High (initial P v) (indices P v start i) := by
    cases i <;> rw [indices] <;> exact (selects h _).1.2.1
  simp only [indices]
  obtain ⟨l,g,r⟩ := (selects h (indices P v start i+1)).1
  exact ⟨y,g,l,fun k a b => r k a b⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
