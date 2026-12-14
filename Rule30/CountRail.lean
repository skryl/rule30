import Rule30.PeriodicChannel
import Rule30.Square

/-!
A weighted trit program on a finite rail, with a known 40-cell guard
still present at every 12-tick checkpoint through the actual finish.
There are no hypotheses on either exterior.
-/
namespace Rule30.CountRail
open Packet Channel
open Weighted (Op Q cells code width act units)

def reg (q : Q) : Word := ⟨16,trit.state q⟩

def token (c : Op) : Token where
  len := width c
  data := code c
  phase := fun r => if c = Weighted.pad then (if r = 0 ∨ r = 3 then 1 else 2) else 0
  safe := by decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem good : ∀ c q, Fits (token c) (reg q) (reg (act c q)) (units c q) := by
  decide +kernel

theorem width_sum (u : List Op) : span (u.map token) = cells u := by
  induction u <;> simp_all [span,cells,token]

theorem pass (q : Q) (u : List Op) :
    Pass (u.map token) (reg q) (reg (Square.finish u q)) (Square.duration u q) := by
  induction u generalizing q with
  | nil => exact Pass.nil
  | cons c u ih => exact (good c q).pass.comp (ih _)

def guard := 0xfc710fc710

def beats : List Op → Q → Nat
  | [], _ => 0
  | c::u, q => units c q + beats u (act c q)

theorem ticks (u : List Op) (q : Q) : Square.duration u q = 12*beats u q := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => rw [Square.duration,beats,ih,Nat.mul_add]

structure Supply (x : Row) (a : Int) (q : Q) (u : List Op) : Prop where
  guarded : Has x a 40 guard
  ready : Ready x (a+40+↑(cells u)) (reg q) (u.map token)

variable {x : Row} {a : Int} {q : Q} {c : Op} {u : List Op}

theorem Supply.next (h : Supply x a q (c::u)) :
    (∀ k ≤ units c q, Has (run x (12*k)) (a+↑(12*k)) 40 guard) ∧
    Supply (run x (12*units c q)) (a+↑(12*units c q)) (act c q) u := by
  obtain ⟨init,r⟩ := h
  rw [cells,List.map_cons,Int.natCast_add] at r
  obtain ⟨after,track⟩ := r.watch (good c q)
  rw [width_sum,show (token c).len = width c by rfl] at track
  rw [show (token c).len = width c by rfl] at after
  have safe (k : Nat) (hk : k ≤ units c q) :
      Has (run x (12*k)) (a+↑(12*k)) 40 guard := by
    induction k with
    | zero => simpa [run]
    | succ k ih =>
      intro i hi
      by_cases left : i < 16
      · have known := ((ih (by omega)).after (m:=16) 12 (by decide)).replace
          (m:=16) (b:=guard) (by decide) (by decide +kernel)
        rw [Nat.mul_succ,run_add,Int.natCast_add,← Int.add_assoc]
        exact known i left
      · rw [init i hi,show a+↑(12*(k+1))+↑i = a+↑i+↑(12*(k+1)) by omega,
          track (k+1) hk _ (by omega) (by omega)]
  refine ⟨safe,safe _ (Nat.le_refl _),?_⟩
  rwa [show a+40+(↑(width c)+↑(cells u))+↑(12*units c q)-↑(width c) =
    a+↑(12*units c q)+40+↑(cells u) by omega] at after

theorem Supply.complete (h : Supply x a q u) :
    (∀ k ≤ beats u q, Has (run x (12*k)) (a+↑(12*k)) 40 guard) ∧
    Has (run x (12*beats u q)) (a+↑(12*beats u q)+40) 16 (trit.state (Square.finish u q)) := by
  induction u generalizing x a q with
  | nil =>
    constructor
    · intro k hk
      have z : k = 0 := Nat.eq_zero_of_le_zero hk
      simpa [z,run] using h.guarded
    · simpa [beats,run,Square.finish,cells,reg] using h.ready.reg
  | cons c u ih =>
    obtain ⟨before,after⟩ := h.next
    obtain ⟨safe,out⟩ := ih after
    rw [beats,Square.finish]
    constructor
    · intro k hk
      by_cases first : k ≤ units c q
      · exact before k first
      have z := safe (k-units c q) (by omega)
      rwa [← run_add,Int.add_assoc,← Int.natCast_add,show 12*units c q+12*(k-units c q) = 12*k by omega] at z
    · rw [Nat.mul_add,run_add,Int.natCast_add,← Int.add_assoc]
      exact out

def seed (a : Int) (left : Row) (q : Q) (u : List Op) : Row := fun i =>
  if i < a then left i else initial (a+40+↑(cells u)) (reg q) (u.map token) i

theorem guarded (a : Int) (left : Row) (q : Q) (u : List Op) :
    Has (seed a left q u) a 40 guard := by
  have ok : ∀ i : Fin 40, guard.testBit i.val =
      spacer.data.testBit (19-(39-i.val)%20) := by decide +kernel
  have supply := (tails (a+40+↑(cells u)) (reg q) (u.map token)).1
  rw [width_sum] at supply
  intro i hi
  rw [seed,if_neg (by omega),supply _ (by omega),
    show (a+40+↑(cells u)-↑(cells u)-1-(a+↑i)).toNat = 39-i by omega]
  exact ok ⟨i,hi⟩

theorem prepared (a : Int) (left : Row) (q : Q) (u : List Op) :
    Supply (seed a left q u) a q u := by
  have h := guarded a left q u
  refine ⟨h,?_,?_⟩
  · rw [← List.append_nil (u.map token)]
    apply Tape.prepend
    · rw [width_sum,Tape]
      refine ⟨2,?_⟩
      intro i hi
      have eq : ∀ k : Fin 24, (joint 2).testBit k.val = guard.testBit (16+k.val) :=
        by decide +kernel
      rw [show (joint 2).testBit i = guard.testBit (16+i) from eq ⟨i,hi⟩,
        h (16+i) (by omega)]
      congr 1
      omega
    · intro i hi
      rw [width_sum] at hi
      rw [seed, if_neg (by omega),initial, if_pos (by omega),
        show (a+40+↑(cells u)-1-(a+40+↑(cells u)-1-↑i)).toNat = i by omega]
  · intro i hi
    rw [seed,if_neg (by omega)]
    exact (initialized (a+40+↑(cells u)) (reg q) (u.map token) 0).reg i hi

theorem blank (a : Int) (left : Row) (q : Q) (u : List Op) :
    ∀ i ≥ a+40+↑(cells u)+16, seed a left q u i = false := by
  intro i hi
  rw [seed,if_neg (by omega)]
  exact (tails _ _ _).2 i hi

end Rule30.CountRail
