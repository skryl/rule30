import Rule30.DoubleTapePentLiteral
import Rule30.DoubleTapePentPatch

/-!
Every prefix of a five-state branching program is visible at the same
four station sites. The sole command pin also has a constant location.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Word
open Two.Feedback
set_option Elab.async false

def program (w : List Bool) : Stream := fun i => literal (w[i]?.getD false)

theorem period (w : List Bool) (i : Nat) : (program w i).period=6201 := rfl

theorem clock (w : List Bool) (i : Nat) : Stream.clock (program w) i=6201*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,period,Nat.mul_succ]

theorem at_index (w : List Bool) {i : Nat} (h : i<w.length) : program w i=literal w[i] := by
  rw [program,List.getElem?_eq_getElem h]
  rfl

theorem state (w : List Bool) (q : State) {i : Nat} (h : i≤w.length) :
    Stream.state (program w) q i=label (Five.eval (w.take i) (label q)) := by
  induction i with
  | zero => exact (unlabel q).symm
  | succ i ih =>
    rw [Stream.state,ih (by omega),at_index w h,literal_next,unlabel,
      List.take_succ_eq_append_getElem h,Five.compose]
    rfl

theorem output (w : List Bool) (q : State) :
    Stream.state (program w) q w.length=label (Five.eval w (label q)) := by
  rw [state w q (Nat.le_refl _),List.take_length]

variable {w : List Bool} {x : Row} {q : State} {i : Nat}

theorem prefix_state (h : Stream.Patch (program w) x q w.length) (l : i≤w.length) :
    label (read (run x (6201*i)))=Five.eval (w.take i) (label q) := by
  rw [←clock w,h.read l,state w q l,unlabel]

theorem command (h : Stream.Patch (program w) x q w.length) (l : i<w.length) :
    run x (6201*i+533) (-249)=w[i] := by
  obtain ⟨y,b,e⟩ := h.complete
  have r (j : Nat) :
      Stream.Ready (program w) j (run y (Stream.clock (program w) j))
        (Stream.state (program w) q j) := by
    induction j with
    | zero => exact b
    | succ j ih => rw [Stream.clock,run_add,Stream.state];exact ih.step.2
  have f := (r i).prepared
  rw [at_index w l] at f
  have a := pin (b:=w[i]) f (r i).2
  rw [clock] at e
  rw [clock,←run_add] at a
  refine Eq.trans ?_ a
  apply light_cone
  exact fun _ _ _ => e _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Word
