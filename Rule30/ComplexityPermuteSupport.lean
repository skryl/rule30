import Rule30.ComplexityPermuteProgram

/-! Reverse support of a signed query in a switch network. Each
switch adds at most one possible input label. Positions may be far
apart and a disabled switch still counts as a possible move. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 3000000
set_option Elab.async false
variable {α : Type} {n : Nat}

structure Switch (α : Type) (n : Nat) where
  first : Fin n
  second : Fin n
  bit : Pin α

abbrev Network (α : Type) (n : Nat) := Nat → Switch α n

variable (s : Switch α n)
def flip (x : Fin n) :=
  if x=s.first then s.second else if x=s.second then s.first else x

theorem twice (x : Fin n) : flip s (flip s x)=x := by
  by_cases a : x=s.first
  · subst x
    by_cases b : s.second=s.first <;> simp [flip,b]
  by_cases b : x=s.second
  · subst x
    simp [flip,a]
  simp [flip,a,b]

def step (v : α → Bool) (x : Fin n) := if load v s.bit then flip s x else x

theorem bij (v : α → Bool) : Bij (step s v) := by
  have e (x : Fin n) : step s v (step s v x)=x := by
    unfold step
    cases load v s.bit <;> simp [twice]
  intro z
  refine ⟨step s v z,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [←h,e]
  · rw [h,e]

def add (a : Fin n) (ys : List (Fin n)) := if a∈ys then ys else a::ys

theorem memberAdd (a b : Fin n) (ys : List (Fin n)) :
    b∈add a ys ↔ b=a ∨ b∈ys := by
  unfold add
  split
  next h => exact ⟨Or.inr,fun e => e.elim (fun q => q.symm ▸ h) id⟩
  next => exact List.mem_cons

theorem addForm (a : Fin n) (ys : List (Fin n)) (h : ys.Nodup) :
    (add a ys).Nodup ∧ (add a ys).length≤ys.length+1 := by
  unfold add
  split
  next => exact ⟨h,by omega⟩
  next e => exact ⟨List.nodup_cons.mpr ⟨e,h⟩,Nat.le_refl _⟩

def grow (ys : List (Fin n)) :=
  if s.first∈ys then add s.second ys else if s.second∈ys then add s.first ys else ys

theorem growForm (ys : List (Fin n)) (h : ys.Nodup) :
    (grow s ys).Nodup ∧ (grow s ys).length≤ys.length+1 := by
  unfold grow
  split
  · exact addForm _ _ h
  split
  · exact addForm _ _ h
  exact ⟨h,by omega⟩

theorem keep {ys : List (Fin n)} {x : Fin n} (b : x∈ys) : x∈grow s ys := by
  unfold grow
  split
  · exact (memberAdd ..).mpr (.inr b)
  split
  · exact (memberAdd ..).mpr (.inr b)
  exact b

theorem prior (v : α → Bool) (ys : List (Fin n)) (x : Fin n)
    (b : step s v x∈ys) : x∈grow s ys := by
  unfold step at b
  split at b
  · unfold flip at b
    split at b
    next e =>
      rw [e,grow]
      split
      · exact (memberAdd ..).mpr (.inr (by assumption))
      rw [memberAdd]
      exact .inl rfl
    split at b
    next e => rw [e,grow,if_pos b,memberAdd];exact .inl rfl
    exact keep _ b
  exact keep _ b

def pushEnd (p : End n) (ys : List (Fin n)) :=
  match p with
  | none => ys
  | some z => add z ys

def seeds (p q : End n) := pushEnd p (pushEnd q [])

theorem small (p q : End n) : (seeds p q).Nodup ∧ (seeds p q).length≤2 := by
  have h : (pushEnd q []).Nodup ∧ (pushEnd q []).length≤1 := by
    cases q with
    | none => exact ⟨List.nodup_nil,by simp [pushEnd]⟩
    | some z => exact addForm z [] List.nodup_nil
  cases p with
  | none => exact ⟨h.1,Nat.le_trans h.2 (by decide)⟩
  | some z =>
    have e := addForm z _ h.1
    exact ⟨e.1,Nat.le_trans e.2 (Nat.succ_le_succ h.2)⟩

theorem seeded (p q : End n) (x : Fin n) :
    x∈seeds p q ↔ some x=p ∨ some x=q := by
  cases p <;> cases q <;> simp [seeds,pushEnd,memberAdd]

variable (a : Network α n)
def layers (v : α → Bool) : Layers n := fun t => step (a t) v

def before : Nat → Nat → List (Fin n) → List (Fin n)
  | 0,t,ys => grow (a t) ys
  | d+1,t,ys => before d t (before d (t+2^d) ys)

theorem covers (v : α → Bool) (d t : Nat) (ys : List (Fin n)) (x : Fin n)
    (e : go (layers a v) d t x∈ys) : x∈before a d t ys := by
  induction d generalizing t ys x with
  | zero => exact prior _ _ _ _ e
  | succ d ih => exact ih _ _ _ (ih _ _ _ e)

theorem size (d t : Nat) (ys : List (Fin n)) (h : ys.Nodup) :
    (before a d t ys).Nodup ∧ (before a d t ys).length≤ys.length+2^d := by
  induction d generalizing t ys with
  | zero => exact growForm _ _ h
  | succ d ih =>
    obtain ⟨b,c⟩ := ih (t+2^d) ys h
    obtain ⟨e,f⟩ := ih t _ b
    rw [before,Nat.pow_succ]
    exact ⟨e,by omega⟩

def limit (n d : Nat) := min n (2^d+2)

def candidates (d t : Nat) (p q : End n) :=
  if n≤2^d+2 then List.finRange n else before a d t (seeds p q)

theorem bounded (d t : Nat) (p q : End n) :
    (candidates a d t p q).Nodup ∧ (candidates a d t p q).length≤limit n d := by
  unfold candidates limit
  split
  · exact ⟨nodup n,by rw [List.length_finRange];omega⟩
  have h := small p q
  have b := size a d t _ h.1
  exact ⟨b.1,by omega⟩

theorem reach (v : α → Bool) (d t : Nat) (p q : End n) (x : Fin n)
    (e : some (go (layers a v) d t x)=p ∨ some (go (layers a v) d t x)=q) :
    x∈candidates a d t p q := by
  unfold candidates
  split
  · exact member x
  exact covers _ _ _ _ _ _ ((seeded ..).mpr e)

end Rule30.Complexity.Uniform.Route.Permute.Link
