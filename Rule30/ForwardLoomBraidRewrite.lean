import Rule30.ForwardLoomBraidShelf

/-! Counterfactual tests. Replace any old gates, leave the newest
one untouched, and release. Every later checkpoint keeps exactly those
edits, and the live program continues unchanged. Replacing old inputs
alone requires editing only their direct pin and register cells. -/
namespace Rule30.ForwardLoom.Braid.Shelf

def paint (x : Row) (c : Nat → Record) : Nat → Row
  | 0 => x
  | n+1 => fun j => if address n-22≤j ∧ j≤address n+8
      then (c n).image (j-address n) else paint x c n j

def replace (h c : Nat → Record) (n i : Nat) := if i<n then c i else h i

variable {x : Row} {p : Tape} {a : Bool} {n i m : Nat} {j : Int} {h : Nat → Record}

theorem inside (x : Row) (c : Nat → Record) (z : i<n)
    (u : address i-22≤j) (v : j≤address i+8) :
    paint x c n j=(c i).image (j-address i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [paint]
    by_cases e : i=n
    · subst i;rw [if_pos ⟨u,v⟩]
    have t := apart (show i<n by omega)
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem outside (x : Row) (c : Nat → Record)
    (z : ∀i<n, j<address i-22 ∨ address i+8<j) : paint x c n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := z n (by omega)
    simp only [paint]
    rw [if_neg (by omega)]
    exact ih (fun i u => z i (by omega))

theorem west (x : Row) (c : Nat → Record) (u : j≤address n+8) :
    paint x c n j=x j :=
  outside x c (fun _ z => Or.inl (Int.lt_of_le_of_lt u (apart z)))

theorem Board.rewrite (g : Board x p a n h) (c : Nat → Record) :
    Board (paint x c n) p a n (replace h c n) := by
  constructor
  · intro j l
    rw [outside _ _ (fun i _ => Or.inr (by unfold address pos;omega))]
    exact g.blank j l
  · constructor
    · intro i l
      rw [view,west _ _ (by unfold address;omega)]
      exact g.frontier.west i l
    intro i l
    rw [view,west _ _ (by unfold address;omega)]
    exact g.frontier.block i l
  · intro i u
    rw [replace,if_pos u]
    exact Slot.load (fun _ l v => inside x c u l v)
  intro i u
  rw [replace,if_neg (by omega)]
  exact g.future _ u

theorem Board.remember (g : Board x p a n h) (c : Nat → Record) (z : n≤m) (u : i<n) :
    Slot (east (paint x c n) (clock m-clock n)) (address i) (c i) := by
  have g' := ((g.rewrite c).later z).old i (by omega)
  rwa [replace,if_pos u] at g'

def Record.inputs (r : Record) (a b : Bool) : Record := ⟨r.key,a,b,r.next⟩

theorem Slot.onlyInputs {r : Record} (s : Slot x j r)
    (a b : Bool) {k : Int} (l : j-22≤k) (u : k≤j+8) (b0 : k≠j) (a8 : k≠j+8) :
    (r.inputs a b).image (k-j)=x k := by
  rw [Record.image]
  split
  · have z := s.present (k-j+22).toNat (by change _<22;omega)
    change r.op.bits.testBit _=x (j+(-22+↑(k-j+22).toNat)) at z
    rw [show j+(-22+↑(k-j+22).toNat)=k by omega] at z
    exact z
  have z := s.block (k-j).toNat (by omega)
  rw [view,show j+(0+↑(k-j).toNat)=k by omega] at z
  rw [←z]
  have same : ∀d e v w : Bool, ∀t : Fin 8, 0<t.val →
      (State.word ⟨d,true,false,e⟩).testBit t.val=
        (State.word ⟨v,true,false,w⟩).testBit t.val := by decide +kernel
  exact same a b r.acc r.pin ⟨(k-j).toNat,by omega⟩ (by change 0<(k-j).toNat;omega)

theorem Board.onlyInputs (g : Board x p a n h) (u v : Nat → Bool) (k : Int)
    (off : ∀i<n, k≠address i ∧ k≠address i+8) :
    paint x (fun i => (h i).inputs (u i) (v i)) n k=x k := by
  by_cases e : ∃i, i<n ∧ address i-22≤k ∧ k≤address i+8
  · obtain ⟨i,l,r,t⟩ := e
    rw [inside _ _ l r t]
    exact (g.old i l).onlyInputs _ _ r t (off i l).1 (off i l).2
  apply outside
  intro i l
  have z : ¬(i<n ∧ address i-22≤k ∧ k≤address i+8) := fun d => e ⟨i,d⟩
  omega

end Rule30.ForwardLoom.Braid.Shelf
