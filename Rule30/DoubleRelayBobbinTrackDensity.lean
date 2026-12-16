import Rule30.DoubleRelayBobbinTrackEscape

/-! Apart from the unfinished first record, every queue reached by
the eight appendants is a concatenation of records of lengths 8 to 12
with one high per record. This holds after every individual tag step. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Shape
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def highs (w : Word) := (w.filter id).length
def lows (w : Word) := (w.filter (!·)).length

theorem highs_add (u v : Word) : highs (u++v)=highs u+highs v := by
  rw [highs,List.filter_append,List.length_append];rfl

theorem counts (w : Word) : highs w+lows w=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [highs,lows] at * <;> omega

inductive Records : Word → Prop where
  | nil : Records []
  | cons {u v} : highs u=1 → 8≤u.length → u.length≤12 → Records v → Records (u++v)

def Framed (w : Word) :=
  ∃ u v,w=u++v ∧ u.length<12 ∧ highs u≤1 ∧ Records v

variable {u v P w : Word}

theorem Records.single (h : highs u=1) (l : 8≤u.length) (r : u.length≤12) : Records u := by
  simpa using Records.cons h l r .nil

theorem Records.add (a : Records u) (b : Records v) : Records (u++v) := by
  induction a with
  | nil => exact b
  | cons h l r _ ih => rw [List.append_assoc];exact .cons h l r ih

theorem Records.framed (a : Records u) : Framed u := ⟨[],u,rfl,by decide,by decide,a⟩

theorem Records.bounds (a : Records u) : 8*highs u≤u.length ∧ u.length≤12*highs u := by
  induction a with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons h l r a ih =>
    rw [highs_add,h,List.length_append]
    omega

theorem Framed.bounds (a : Framed u) :
    8*highs u≤u.length+8 ∧ u.length≤12*highs u+11 := by
  obtain ⟨x,y,rfl,h,e,f⟩ := a
  have := f.bounds
  rw [highs_add,List.length_append]
  omega

theorem Framed.add (a : Framed u) (b : Records v) : Framed (u++v) := by
  obtain ⟨x,y,rfl,h,e,f⟩ := a
  exact ⟨x,y++v,List.append_assoc ..,h,e,f.add b⟩

private theorem cut (z : Bool) (u v : Word) (l : (z::u).length≤12)
    (h : highs (z::u)≤1) (g : Records v) : Framed (u++v) := by
  have q : highs (z::u)=highs [z]+highs u := highs_add [z] u
  rw [List.length_cons] at l
  exact ⟨u,v,rfl,by omega,by omega,g⟩

theorem Records.drop {z : Bool} (a : Records (z::u)) : Framed u := by
  generalize e : z::u=w at a
  cases a with
  | nil => contradiction
  | @cons x y h l r g =>
    cases x with
    | nil => contradiction
    | cons b x =>
      rw [List.cons_append] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact cut _ _ _ r (Nat.le_of_eq h) g

theorem Framed.drop {z : Bool} (a : Framed (z::u)) : Framed u := by
  obtain ⟨x,y,e,l,h,g⟩ := a
  cases x with
  | nil =>
    rw [List.nil_append] at e
    exact Records.drop (e ▸ g)
  | cons b x =>
    rw [List.cons_append] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact cut _ _ _ (Nat.le_of_lt l) h g

theorem input_records (u : Word) : Records (Weave.input u) := by
  induction u with
  | nil => exact .nil
  | cons b u ih =>
    rw [Weave.input,List.flatMap_cons]
    exact .cons (by cases b <;> rfl) (by cases b <;> decide) (by cases b <;> decide) ih

theorem long_records (h : P≠[]) : Records (long P) := by
  induction P with
  | nil => contradiction
  | cons b P ih =>
    cases P with
    | nil => exact .single (by cases b <;> rfl) (by cases b <;> decide) (by cases b <;> decide)
    | cons d P =>
      rw [long,List.flatMap_cons,List.append_assoc]
      exact .cons (by cases b <;> rfl) (Nat.le_of_eq (bit_length b).symm)
        (by rw [bit_length];decide) (ih (by simp))

theorem rule_records (h : P≠[]) (i : Fin (table P).size) :
    Records ((table P).rules i) := by
  have a : (table P).rules i∈appendants P := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [fixed] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with g|g|g|g|g|g|g|g <;> rw [g]
  all_goals first | exact .nil | exact long_records h | exact .single rfl (by decide) (by decide)

theorem Framed.advance (h : P≠[]) {x : CTS.Config (table P)}
    (a : Framed x.tape) : Framed (CTS.next x).tape := by
  rw [CTS.next]
  cases e : x.tape with
  | nil => exact a
  | cons b u =>
    rw [e] at a
    cases b
    · exact a.drop
    exact a.drop.add (rule_records h x.phase)

def launch (P w : Word) := CTS.initial (table P) (Weave.input w)

theorem framed (h : P≠[]) (w : Word) (k : Nat) :
    Framed (iterateSource CTS.next (launch P w) k).tape := by
  induction k with
  | zero => exact (input_records w).framed
  | succ k ih => rw [iter_next];exact ih.advance h

theorem density (h : P≠[]) (w : Word) (k : Nat) :
    let u := (iterateSource CTS.next (launch P w) k).tape
    8*highs u≤u.length+8 ∧ u.length≤12*highs u+11 :=
  (framed h w k).bounds

end Rule30.DoubleRelay.Bobbin.Track.Shape
