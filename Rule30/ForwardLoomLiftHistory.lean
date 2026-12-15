import Rule30.ForwardLoomLiftReturn

/-! Before the physical contact there are d+1 full generated
words, including the original compressed one. After it the pulse
exhibits the signed register at every interior frame. -/
namespace Rule30.SparseTag.Lift
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Books (part main extendsPulse)
open ForwardLoom.Balance (Pulse)
open Focus.Path (elapsed state)

variable (d : Nat) (xs : Line) (b : Bool)

theorem earlier {j : Nat} (l : j≤joint d xs) :
    elapsed program (raw d xs b) j<age d xs := by
  cases b
  · apply Nat.lt_trans _ (interval d xs).1
    exact Focus.Path.earlier (loaded d xs false) rfl
      (fun u g => (path d xs false).live u (by unfold index;omega)) (by omega)
  rw [ageEq]
  exact Focus.Path.earlier (loaded d xs true) rfl (path d xs true).live (by unfold index;omega)

theorem physical (r : Nat) (l : r≤d) :
    let c := clock d xs b
    let j := command d xs r
    let u := elapsed program (raw d xs b) j
    let v := raise r (Books.line xs b)
    u<age d xs ∧ c.State (atPhase 0 (stream v)) u ∧
      c.parse (c.row u) (3*j) (stream v)=true := by
  have a : command d xs r≤joint d xs := by
    have h : size 0 xs≤size r xs := by
      unfold size
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : 0≤r)))
    unfold joint command
    omega
  have g := moving d xs b (command d xs r)
    (fun j f => (path d xs b).live j (by unfold index;omega))
  dsimp only at g ⊢
  have h : state program (raw d xs b) (command d xs r)=
      stage (Books.line xs b) r := (pass d xs b r l).1
  rw [h] at g
  exact ⟨earlier d xs b a,g.1,g.2.1⟩

theorem history (u v : Line) :
    let s := station d (u++v)
    Pulse (run (start d (u++v) b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) b) (ForwardLoom.Weave.value (main 2 1 u) b) := by
  dsimp only
  let s := station d (u++v)
  obtain ⟨w,a⟩ := extendsPulse u v
  have h := s.history (entry d (u++v) b) (part u) w a
  rw [show s.answer (entry d (u++v) b)=b from receives d (u++v) b] at h
  exact h

end Rule30.SparseTag.Lift
