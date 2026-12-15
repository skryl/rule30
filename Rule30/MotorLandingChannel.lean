import Rule30.MotorLandingPreimage

/-! A last-tick difference at an input of the target writes the
decision bit. The unaffected prefix includes the entire left plate. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Ruler (frame same add origin)
open Signal (heard)

structure Drive (x c : Row) (r : Int) (t : Nat) (b : Bool) : Prop where
  before : ∀ u<t, ∀ i, r<i → i≤r+2 → frame x u i=frame c u i
  side : frame x t (r+1)=false
  input : frame x t (r+2)=(!b)
  high : (frame x t (r+2) || frame x t (r+3))=true
  clock : frame c t (r+1)=false ∧ frame c t (r+2)=true

variable {x c : Row} {r : Int} {t : Nat} {b : Bool}

theorem same_low (h : Low x c r t) (d : Drive x c r t b) (u : Nat) (le : u≤t) :
    ∀ i≤r, frame x u i=frame (prelude c r t) u i := by
  induction u with
  | zero => rw [origin,origin];exact h
  | succ u ih =>
    have q (i : Int) (hi : i≤r+2) : frame x u i=frame (prelude c r t) u i := by
      by_cases low : i≤r
      · exact ih (by omega) i low
      exact (d.before _ (by omega) _ (by omega) hi).trans
        (reference c r t u _ (by omega)).symm
    intro i hi
    rw [add,add,Rotor.tick,Rotor.tick,q i (by omega),q (i+1) (by omega),q (i+2) (by omega)]

theorem before (h : Low x c r t) (d : Drive x c r t b) (i : Int) (lt : i<r) :
    frame x (t+1) i=frame (prelude c r t) (t+1) i := by
  have q (k : Int) (le : k≤r+1) : frame x t k=frame (prelude c r t) t k := by
    by_cases low : k≤r
    · exact same_low h d t (Nat.le_refl _) k low
    rw [reference c r t t k (by omega),show k=r+1 by omega,d.side,d.clock.1]
  rw [add,add,Rotor.tick,Rotor.tick,q i (by omega),q (i+1) (by omega),q (i+2) (by omega)]

theorem write (h : Low x c r t) (d : Drive x c r t b) :
    frame x t r=true ∧ frame x (t+1) r=b ∧ frame x (t+1) (r+1)=true := by
  have z := zero c r t
  rw [add,Rotor.tick,reference c r t t (r+1) (by omega),
    reference c r t t (r+2) (by omega),d.clock.1,d.clock.2] at z
  have high : frame x t r=true := by
    rw [same_low h d _ (Nat.le_refl _) r (Int.le_refl _)]
    simpa using z
  rw [add,Rotor.tick,Rotor.tick,high,d.side,show r+1+1=r+2 by omega,
    show r+1+2=r+3 by omega,d.high,d.input]
  simp

theorem armed (h : Low x c r t) (d : Drive x c r t b) :
    Armed (run x (t+1)) (head r t) b := by
  have west (i : Int) (lt : i<r+↑(t+1:Nat)) :
      run x (t+1) i=goal c r t i := by
    have a := before h d (i-↑(t+1:Nat)) (by omega)
    rwa [frame,frame,Int.sub_add_cancel,prepared] at a
  constructor
  · intro i lt
    rw [west i (by unfold head at lt;omega),goal,if_pos lt]
  intro i hi
  by_cases low : i<36
  · rw [west _ (by unfold head;omega),goal,if_neg (by omega),if_pos (by unfold head;omega),
      show (head r t+↑i-head r t).toNat=i by omega]
    exact (show ∀ b : Bool, ∀ i : Fin 36, (mark b).testBit i.val=(mark false).testBit i.val
      by decide +kernel) b ⟨i,low⟩
  have w := (write h d).2
  rcases show i=36 ∨ i=37 by omega with rfl|rfl
  · rw [show head r t+↑(36:Nat)=r+↑(t+1:Nat) by unfold head;omega,←frame,w.1]
    cases b <;> decide
  rw [show head r t+↑(37:Nat)=r+1+↑(t+1:Nat) by unfold head;omega,←frame,w.2]
  cases b <;> decide

theorem detection (h : Low x c r t) (d : Drive x c r t b) (room : Room r t) :
    heard x ↔ b=true := by
  rw [after h room]
  exact Landing.exact (armed h d) (by unfold Room at room;omega)

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
