import Rule30.ComplexityRouteAddress
import Rule30.ComplexityWalk

/-! Ordinary directed reachability when every vertex has at most
one outgoing edge. Leave missing edges missing. Only the target gets
a self-loop for padding a successful walk to the chosen horizon. -/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}
open Reach (Within Path Walk)

abbrev Arc (n : Nat) := Fin n × Fin n
variable (g : Arc n → Bool) (f : Fin n → Option (Fin n)) (z : Fin n)

def Deterministic := ∀x y z : Fin n, g (x,y)=true → g (x,z)=true → y=z

theorem function (h : Deterministic g) :
    ∃f : Fin n → Option (Fin n), ∀x y,g (x,y)=decide (f x=some y) := by
  classical
  have row (x : Fin n) : ∃b : Option (Fin n), ∀y,g (x,y)=decide (b=some y) := by
    by_cases q : ∃y, g (x,y)=true
    · obtain ⟨y,e⟩ := q
      refine ⟨some y,fun b => ?_⟩
      by_cases r : y=b
      · subst b; simp [e]
      have t : g (x,b)≠true := fun p=>r (h x y b e p)
      simp [r,Bool.eq_false_iff.mpr t]
    refine ⟨none,fun y => ?_⟩
    exact Bool.eq_false_iff.mpr (fun k=>q ⟨y,k⟩)
  exact ⟨fun x=>(row x).choose,fun x=>(row x).choose_spec⟩

def pins : Edges (Arc n) n := fun _ x y =>
  if x=z then (if y=z then .o else .z) else .x (x,y)

def stop (x : Fin n) := if x=z then some z else f x

theorem supplied (h : ∀x y,g (x,y)=decide (f x=some y)) :
    Graph g (pins z) (fun _=>stop f z) := by
  intro t x y
  by_cases m : x=z
  · by_cases e : y=z
    · simp [pins,stop,m,load,e]
    simp [pins,stop,m,load,e,Ne.symm e]
  simp [pins,stop,m,load,h]

def travel : Nat → Fin n → Option (Fin n)
  | 0, x => some x
  | k+1, x => (stop f z x).bind (travel k)

theorem glue (k j : Nat) (x : Fin n) :
    travel f z (k+j) x=(travel f z k x).bind (travel f z j) := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add,travel];rfl
  | succ k ih =>
    rw [Nat.succ_add,travel,travel]
    cases stop f z x with
    | none => rfl
    | some b => exact ih b

theorem position (d t : Nat) (x : Fin n) :
    go (fun _=>stop f z) d t x=travel f z (2^d) x := by
  induction d generalizing t x with
  | zero =>
    rw [go,Nat.pow_zero,travel]
    cases stop f z x <;> rfl
  | succ d ih =>
    rw [go,Nat.pow_succ,Nat.mul_two,glue,ih]
    cases travel f z (2^d) x with
    | none => rfl
    | some b => exact ih _ b

theorem reached (h : ∀x y,g (x,y)=decide (f x=some y)) (k : Nat) (x : Fin n) :
    travel f z k x=some z ↔ Within g k x z := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro u
      exact ⟨[],Option.some.inj u,Nat.le_refl _⟩
    rintro ⟨l,w,e⟩
    have t := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    subst l
    exact congrArg some (show x=z from w)
  | succ k ih =>
    by_cases r : x=z
    · subst x
      rw [travel,stop,if_pos rfl,Option.some_bind,ih]
      exact iff_of_true ⟨[],rfl,Nat.zero_le _⟩ ⟨[],rfl,Nat.zero_le _⟩
    rw [travel,stop,if_neg r]
    constructor
    · cases e : f x with
      | none => intro q;contradiction
      | some b =>
        intro a
        obtain ⟨l,w,u⟩ := (ih b).mp a
        exact ⟨b::l,by rw [Walk];exact ⟨by simp [h,e],w⟩,by simpa using u⟩
    rintro ⟨_|⟨b,l⟩,w,u⟩
    · exact (r w).elim
    rw [Walk,h,decide_eq_true_eq] at w
    rw [w.1]
    exact (ih b).mpr ⟨_,w.2,by simpa using u⟩

theorem allPaths (h : Deterministic g) (d : Nat) (l : n≤2^d) (x : Fin n) :
    Balanced.predict (time n d) (fun j=>load g (raw (pins z) d 0 x z j.val))=true ↔
      Path g x z := by
  obtain ⟨b,a⟩ := function g h
  rw [direct _ _ _ (supplied g b z a),decide_eq_true_eq,position,reached g b z a]
  constructor
  · rintro ⟨p,w,_⟩;exact ⟨p,w⟩
  intro e
  obtain ⟨p,w,k⟩ := Reach.bounded.mp e
  exact ⟨p,w,Nat.le_trans k l⟩

end Rule30.Complexity.Uniform.Route
