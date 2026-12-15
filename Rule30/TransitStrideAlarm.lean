import Rule30.TransitStrideErase

/-!
The depth-indexed sets cannot recognize marked cyclic tags or any
nonconstant empty-tape language. A local test may use depth and time
modulo an arbitrary positive integer in addition to its movie.
-/
namespace Rule30.Transit.Stride
open Rotor.Front.Pair.Compass
open Queue.Filter (Mark zero_quiet can_mark)
open CTS (Program Config initial next halted)
open Pulse (Word)
open ForwardSlice (Walk site)
open Drift.Movie (strip)

abbrev Movies (z : Nat) := Fin z → Nat → Bool
abbrev Sets (z : Nat) := Nat → Nat → Movies z → Prop

def fires (d : Walk) (a : Int) (m : Nat) {z : Nat} (test : Sets z) (x : Row) :=
  ∃ t, test (d t) (t%m) (strip z x t (site a d t))

def someHit {z : Nat} (test : Sets z) (s : Sets z) := ∃ k c f, s k c f ∧ test k c f

theorem local_eq {z : Nat} (d : Walk) (a : Int) (m : Nat) (test : Sets z) (x : Row) :
    fires d a m test x ↔ someHit test (views d a m z x) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,_,_,⟨t,rfl,rfl,rfl⟩,h⟩
  rintro ⟨k,c,f,⟨t,rfl,rfl,rfl⟩,g⟩
  exact ⟨t,g⟩

variable {d : Walk} {a : Int} {m z : Nat} {code : Word → Row}

theorem Erased.marked (e : Erased code d a m z) (p : Plan.Target) (G : Sets z → Prop) :
    ¬(∀ w, Mark p w ↔ G (views d a m z (code w))) := by
  intro h
  obtain ⟨N,b⟩ := e
  obtain ⟨v,g⟩ := can_mark p (zeros N)
  have t := (h _).mp g
  rw [b N (Nat.le_refl _)] at t
  exact zero_quiet p (N+1) ((h _).mpr t)

private theorem consume (p : Program) (w : Word) (q : Fin p.size) (k : Nat) :
    Halts next halted (⟨q,List.replicate k false++w⟩ : Config p) ↔
      Halts next halted (⟨⟨(q.val+k)%p.size,Nat.mod_lt _ p.positive⟩,w⟩ : Config p) := by
  induction k generalizing q with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
    let r : Fin p.size := ⟨(q.val+1)%p.size,Nat.mod_lt _ p.positive⟩
    have b := ih r
    have eu : (r.val+k)%p.size=(q.val+(k+1))%p.size := by
      unfold r
      dsimp only
      rw [Nat.mod_add_mod,show q.val+1+k=q.val+(k+1) by omega]
    have eq : (⟨(r.val+k)%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=
        ⟨(q.val+(k+1))%p.size,Nat.mod_lt _ p.positive⟩ := Fin.ext eu
    rw [eq] at b
    rw [←b,List.replicate_succ,List.cons_append]
    constructor
    · rintro ⟨t,h⟩
      cases t with
      | zero => contradiction
      | succ t => exact ⟨t,h⟩
    rintro ⟨t,h⟩
    exact ⟨t+1,h⟩

def Empties (p : Program) (w : Word) := Halts next halted (initial p w)

theorem Erased.empty (e : Erased code d a m z) (p : Program) (G : Sets z → Prop)
    (h : ∀ w, Empties p w ↔ G (views d a m z (code w))) : ∀ w, Empties p w := by
  obtain ⟨N,b⟩ := e
  let n := (N+1)*p.size-1
  have pos := Nat.le_mul_of_pos_right (N+1) p.positive
  have l : N≤n := by unfold n;omega
  have pad (w : Word) : Empties p (zeros n++w) ↔ Empties p w := by
    have g := consume p w ⟨0,p.positive⟩ (n+1)
    have eq : (0+(n+1))%p.size=0 := by
      rw [Nat.zero_add,show n+1=(N+1)*p.size by unfold n;omega,Nat.mul_mod_left]
    have v : (⟨(0+(n+1))%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=
        ⟨0,p.positive⟩ := Fin.ext eq
    rw [v] at g
    exact g
  have u := (pad []).mpr ⟨0,rfl⟩
  rw [List.append_nil] at u
  intro w
  apply (pad w).mp
  rw [h,b _ l]
  exact (h _).mp u

theorem Erased.noLocal (e : Erased code d a m z) (p : Plan.Target) (test : Sets z) :
    ¬(∀ w, Mark p w ↔ fires d a m test (code w)) := by
  intro h
  apply e.marked p (someHit test)
  intro w
  rw [h,local_eq]

theorem Binary.noLocal (p : Plan.Target) (h : Stays d) (a : Int) (clock : 0<m)
    (test : Sets z) :
    ¬(∀ w, Mark p w ↔ fires d a m test ((Queue.code p.prog).row w)) :=
  (Binary.erased p.prog h a clock z).noLocal p test

theorem Hex.noLocal (p : Plan.Target) (h : Stays d) (a : Int) (clock : 0<m)
    (test : Sets z) :
    ¬(∀ w, Mark p w ↔ fires d a m test (Ring.code.row w)) :=
  (Hex.erased h a clock z).noLocal p test

end Rule30.Transit.Stride
