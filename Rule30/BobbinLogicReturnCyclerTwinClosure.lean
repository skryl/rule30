import Rule30.BobbinLogicReturnCyclerTwinSuccessor

/-! Propagate the finite successor search along the state graph
of a table. Reaching a state over one defined edge gives candidates
for either live symbol there. Only two of the four neighbor pairs
are needed for this enumeration. A final check tests every pair. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
set_option Elab.async false

theorem unchanged (f : Frame) : adjust f 1 0 1 0=f := by
  cases f
  simp only [adjust,Action.rep,List.append_nil,List.nil_append]

theorem Like.refl (f : Frame) : Like f f := ⟨Calls.Ages.Fold.Same.refl _,fun _ _ => rfl⟩

def either {α : Type} (f : Bool → List α) := f false++f true

theorem contains {α : Type} {f : Bool → List α} {x : α} (b : Bool) (h : x∈f b) :
    x∈either f := by
  cases b
  · exact List.mem_append.mpr (.inl h)
  · exact List.mem_append.mpr (.inr h)

def initial (k : Nat) (l : Loader) :=
  either fun b => options l.duration (adjust l.start 1 0 k (cell b)) 1 0 1 0

def neighbors (k h : Nat) (f : Frame) :=
  either fun b => either fun left => either fun write =>
    let a := adjust f k (cell b) k (cell b)
    let i := k*cell b+cell write
    if left then options h a 1 0 (k*k) i else options h a (k*k) i 1 0

def pool (k h : Nat) (l : Loader) : Nat → List Frame
  | 0 => initial k l
  | n+1 =>
    let x := pool k h l n
    x++x.flatMap (neighbors k h)

variable {σ : Type} {p : Table σ} {u : Program σ} {s : σ} {l : Loader} {b : Bool}

theorem started (a : prepared p u s l) (g : (p s b).isSome=true) :
    normalize (u.layout s b) ∈ initial u.radix l := by
  have e := a b
  rw [g] at e
  unfold initial
  apply contains b
  apply listed _ (by decide) (by decide)
  rw [unchanged]
  exact e

theorem outgoing {x : Bool} {d : Move σ} (a : passes p u)
    (e : p s x=some d) (g : (p d.state b).isSome=true) :
    normalize (u.layout d.state b) ∈ neighbors u.radix u.period (normalize (u.layout s x)) := by
  have z := a.2.2 s x
  rw [instruction,e] at z
  have y := z b b
  have v : 0<u.radix := Nat.lt_of_lt_of_le (show 0<2 by decide) a.1
  have w := Nat.mul_pos v v
  unfold neighbors
  apply contains b
  apply contains d.left
  apply contains d.write
  have i := (equivalent (u.layout s x)).adjust u.radix (cell b) u.radix (cell b)
  cases t : d.left <;>
    simp only [branch,t,g,Bool.false_eq_true,if_false,if_true] at y ⊢
  · exact listed (y.replace i (fun _ => Like.refl _)) w (by decide)
  · exact listed (y.replace i (fun _ => Like.refl _)) (by decide) w

variable {n : Nat}

def reachable (p : Table (Fin n)) (s : Fin n) : Nat → Fin n → Bool
  | 0,t => t==s
  | m+1,t => reachable p s m t || (List.finRange n).any fun i =>
      reachable p s m i && [false,true].any fun c => (p i c).map Move.state == some t

def covers (p : Table (Fin n)) (s : Fin n) (m : Nat) :=
  ∀i b, (p i b).isSome=true → reachable p s m i

instance (p : Table (Fin n)) (s : Fin n) (m : Nat) : Decidable (covers p s m) := by
  unfold covers
  infer_instance

theorem included {p : Table (Fin n)} {s t : Fin n} {u : Program (Fin n)}
    {m : Nat} (a : passes p u) (e : prepared p u s l)
    (r : reachable p s m t) (g : (p t b).isSome=true) :
    normalize (u.layout t b)∈pool u.radix u.period l m := by
  induction m generalizing t b with
  | zero =>
    rw [reachable,beq_iff_eq] at r
    subst t
    exact started e g
  | succ m ih =>
    rw [pool]
    apply List.mem_append.mpr
    rw [reachable,Bool.or_eq_true] at r
    rcases r with h|h
    · exact .inl (ih h g)
    obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
    obtain ⟨v,y⟩ := Bool.and_eq_true _ _ |>.mp z
    obtain ⟨c,_,d⟩ := List.any_eq_true.mp y
    rw [beq_iff_eq] at d
    cases k : p i c with
    | none => simp [k] at d
    | some y =>
      have eq : y.state=t := by rw [k] at d;exact Option.some.inj d
      subst t
      exact .inr (List.mem_flatMap.mpr ⟨_,ih (b:=c) v (by rw [k];rfl),outgoing a k g⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
