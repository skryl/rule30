import Rule30.TrackSpoolQuotientLinkWitness

/-!
An ordinary two-counter source. In two instructions it tries two
positive decrements, continuing on success and halting if it cannot
make both. This theorem is for one pair of instructions. It does
not reinstall its own output markers for the next pair.
-/
namespace Rule30.TrackSpool.Quotient.Link.Machine
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

def program : Fin 3 → Two.Instr (Fin 3)
  | 0 => .decX 1 1
  | 1 => .decX 0 2
  | 2 => .halt

def state (x y : Nat) : Two.Config (Fin 3) := ⟨0,x,y⟩
def after (x y n : Nat) := iterateSource (Two.step program) (state x y) n

def represents (w : Tape) (s : Two.Config (Fin 3)) :=
  w.count true=Two.Prime.pack s.x s.y

theorem one (x y : Nat) : after x y 1=⟨1,x-1,y⟩ := by
  cases x <;> rfl

theorem second (x y : Nat) : after x y 2=⟨if x≤1 then 2 else 0,x-2,y⟩ := by
  cases x with
  | zero => rfl
  | succ x => cases x <;> rfl

theorem done (x y : Nat) : Two.stopped program (after x y 2) ↔ x≤1 := by
  rw [Two.stopped,second]
  dsimp only
  split <;> simp [program, *]

theorem delta (x y : Nat) : division (Two.Prime.pack x y)=Two.Prime.pack (x-1) y := by
  cases x with
  | zero => simp [division,Two.Prime.testX]
  | succ x => simp [division,Two.Prime.incX,Nat.mul_div_cancel_left]

theorem two_steps (x y : Nat) (w : Tape) (e : represents w (state x y)) :
    let z := board w
    let n := w.length
    let u := mask false z n
    let v := mask true z n
    represents u (after x y 1) ∧ represents v (after x y 2) ∧
    v=thin u ∧
    (∀t,detector.fires (run z t) ↔
      t=Dock.date (duration n) ∧ Two.stopped program (after x y 2)) := by
  obtain ⟨m,k,l,g⟩ := two w
  change w.count true=Two.Prime.pack x y at e
  rw [e,delta] at m
  rw [e,delta,delta] at l
  dsimp only
  refine ⟨?_,?_,k,?_⟩
  · rw [represents,one];exact m
  · rw [represents,second];exact l
  intro t
  rw [g t,m,done]
  have r := Two.Prime.testX (x-1) y
  omega

theorem witness (x y : Nat) (w : Tape) (e : represents w (state x y)) (l : 2≤x) :
    ∃u v,Present w u v := by
  rw [eligible]
  change w.count true=Two.Prime.pack x y at e
  obtain ⟨k,a⟩ := Nat.exists_eq_add_of_le l
  rw [e,a,Nat.add_comm]
  rw [show k+2=k+1+1 by omega,Two.Prime.incX,Two.Prime.incX]
  have p : 0<Two.Prime.pack k y := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  omega

end Rule30.TrackSpool.Quotient.Link.Machine
