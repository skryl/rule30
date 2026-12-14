import Rule30.Quad.Signed
import Rule30.Preload

/-!
A 40-cell guard remains unchanged in right-moving coordinates at
every beat of a four-state program. A countdown header can therefore
run while the two raw inputs determine the actual arrival time.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel
open CountRail (guard)
open Countdown (header edge phase)

theorem cells_cons (g : Op) (u : List Op) : cells (g::u) = width g + cells u := rfl

structure Supply (x : Row) (a : Int) (q : Q) (u : List Op) : Prop where
  guarded : Has x a 40 guard
  ready : Ready x (a+40+↑(cells u)) (reg q) (tokens u)

variable {x : Row} {a : Int} {q : Q} {g : Op} {u : List Op}

theorem Supply.next (h : Supply x a q (g::u)) :
    (∀ k ≤ units g q, Has (run x (12*k)) (a+↑(12*k)) 40 guard) ∧
    Supply (run x (time g q)) (a+↑(time g q)) (act g q) u := by
  obtain ⟨init,r⟩ := h
  rw [cells_cons,Int.natCast_add] at r
  obtain ⟨⟨cmd,tape⟩,input⟩ := r
  obtain ⟨out,track⟩ := respond (g:=g) (q:=q) (u:=tokens u)
    (j:=a+40+(↑(width g)+↑(cells u))) tape cmd (Register.source input g)
  rw [show span (tokens u) = cells u by rfl] at track
  have safe (k : Nat) (hk : k ≤ units g q) :
      Has (run x (12*k)) (a+↑(12*k)) 40 guard := by
    induction k with
    | zero => simpa [run]
    | succ k ih =>
      intro i hi
      by_cases left : i < 16
      · have known := ((ih (by omega)).after (m:=16) 12 (by decide)).replace
          (m:=16) (b:=guard) (by decide) (by decide +kernel)
        rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
        exact known i left
      rw [init i hi,show a+↑(12*(k+1))+↑i=a+↑i+↑(12*(k+1)) by omega,
        track (k+1) hk _ (by omega) (by omega)]
  refine ⟨safe,safe _ (Nat.le_refl _),?_⟩
  rwa [show a+40+(↑(width g)+↑(cells u))+↑(time g q)-↑(width g) =
    a+↑(time g q)+40+↑(cells u) by omega] at out

theorem Supply.complete (h : Supply x a q u) :
    (∀ k ≤ beats q u, Has (run x (12*k)) (a+↑(12*k)) 40 guard) ∧
    Register (run x (12*beats q u)) (a+↑(12*beats q u)+40) (finish q u) := by
  induction u generalizing x a q with
  | nil =>
    constructor
    · intro k hk
      have z : k=0 := Nat.eq_zero_of_le_zero hk
      simpa [z,run] using h.guarded
    simpa [beats,run,finish,cells,tokens,span,reg,Register] using h.ready.reg
  | cons g u ih =>
    obtain ⟨before,after⟩ := h.next
    obtain ⟨safe,out⟩ := ih after
    rw [beats,finish]
    constructor
    · intro k hk
      by_cases first : k ≤ units g q
      · exact before k first
      have z := safe (k-units g q) (by omega)
      unfold time at z
      rwa [←run_add,Int.add_assoc,←Int.natCast_add,show 12*units g q+12*(k-units g q)=12*k by omega] at z
    rw [Nat.mul_add,run_add,Int.natCast_add,←Int.add_assoc]
    exact out

structure Loaded (x : Row) (a : Int) (q : Q) (u : List Op) : Prop where
  clock : Has x a 27 header
  program : Supply x (a+27) q u

theorem Loaded.safe (h : Loaded x a q u) (k : Nat) (hk : k ≤ beats q u) :
    Has (run x (12*k)) (edge a k+27) 40 guard := by
  have z := h.program.complete.1 k hk
  rwa [show a+27+↑(12*k)=edge a k+27 by unfold edge;omega] at z

theorem Loaded.trace (h : Loaded x a q u) (k : Nat) (hk : k ≤ beats q u) :
    Has (run x (12*k)) (edge a k) 27 (phase k) := by
  induction k with
  | zero => simpa [edge,run,phase] using h.clock
  | succ k ih =>
    have v := (ih (by omega)).append (h.safe k (by omega))
    have y := v.after (m:=27) 12 (by decide)
    rw [phase,Nat.mul_succ,run_add]
    intro i hi
    rw [Countdown.beat,Nat.testBit_and,show (ones 27).testBit i=true by simp [hi],Bool.and_true,y _ hi]
    congr 1
    unfold edge
    omega

def contact (h : Nat) (s : Q) := join 1 67 (join 1 27 h guard) (state s)

theorem Loaded.contact (h : Loaded x a q u) :
    let k := beats q u
    Has (run x (12*k)) (edge a k) 89 (Quad.contact (phase k) (finish q u)) := by
  let k := beats q u
  have a1 := h.trace k (Nat.le_refl _)
  have a2 := h.safe k (Nat.le_refl _)
  have a3 := h.program.complete.2
  rw [show a+27+↑(12*beats q u)+40=edge a k+↑(27+40:Nat) by unfold edge k;omega] at a3
  exact (a1.append a2).append a3

end Rule30.Quad
