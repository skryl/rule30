import Rule30.PentaDelayGate

/-! Control words that relay either packet at any delay of five or more visits. The first low enables the tap. The remaining positions depend only on the desired lag. -/
namespace Rule30.Penta.Delay
open Rule30.Two.Feedback
open Five (Live Held packet load act eval compose)
open Five.Dwell (profile)
open Print (stepBy pulse)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y : Row} {s : Digit} {b : Bool} {u v : Word}

def pad (n : Nat) : Word := List.replicate (2*n) true
def bridge (k : Nat) : Word :=
  (if k%2=0 then [false,false,false,false] else [false,false,false,true,false]) ++ pad (k/2)
def span (k : Nat) : Word := false :: bridge k

theorem pad_id (n : Nat) (s : Digit) : eval (pad n) s=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f : ∀a : Digit, Five.act true (Five.act true a)=a := by decide +kernel
    simp only [pad,Nat.mul_succ,List.replicate_succ,Five.eval,f]
    exact ih

theorem bridge_length (k : Nat) : (bridge k).length=4+k := by
  unfold bridge pad
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] <;> omega

theorem span_length (k : Nat) : (span k).length=5+k := by
  rw [span,List.length_cons,bridge_length];omega

theorem deliver (k : Nat) (b : Bool) : eval (bridge k) (entered b)=phase b := by
  rw [bridge,compose,pad_id]
  split <;> cases b <;> rfl

theorem both (k : Nat) (b : Bool) : eval (span k) (phase b)=phase b := by
  have a : Five.act false (phase b)=entered b := by cases b <;> rfl
  rw [span,Five.eval,a,deliver]

private theorem short (w : Word) (l : w.length≤3) :
    ¬(eval w (entered false)=phase false ∧ eval w (entered true)=phase true) := by
  match w with
  | [] => decide
  | [a] => cases a <;> decide
  | [a,b] => cases a <;> cases b <;> decide
  | [a,b,c] => cases a <;> cases b <;> cases c <;> decide
  | _::_::_::_::_ => simp at l

theorem minimum :
    (∃w : Word,w.length=4 ∧ ∀a,eval w (entered a)=phase a) ∧
    ∀w : Word,(∀a,eval w (entered a)=phase a) → 4≤w.length := by
  refine ⟨⟨bridge 0,rfl,deliver 0⟩,fun w h => ?_⟩
  exact Nat.le_of_not_gt (fun e => short w (by omega) ⟨h false,h true⟩)

theorem carry (k : Nat) (h : Live x (span k ++ v) y (phase b)) :
    Live (stepBy x (5+k)) v y (phase b) := by
  have g : Live (stepBy x (span k).length) v y (eval (span k) (phase b)) :=
    Five.Live.execute h
  rwa [span_length,both] at g

theorem store (k : Nat) (h : Live x (span k ++ v) y (phase b)) (c : Bool) :
    Live (stepBy (resume x c) (4+k)) v y (phase c) := by
  have e : Live (resume x c) (bridge k ++ v) y (entered c) := link h c
  have f : Live (stepBy (resume x c) (bridge k).length) v y (eval (bridge k) (entered c)) :=
    Five.Live.execute e
  rwa [bridge_length,deliver] at f

end Rule30.Penta.Delay
