import Rule30.BobbinLogicReturnCyclerTwinLamp

/-!
A finite compilation with three common control words for all
sizes of the two initial registers. At a fixed offset in each step
a literal bit of the binary source reports the chosen predicate.
No decoder for phase histories is required for this bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

variable {σ : Type} (code : σ → Digit → Op) (f : σ → Digit → σ)

inductive Walk : σ → Nat → Nat → List Digit → σ → Nat → Nat → Nat → Prop
  | stop (s : σ) (n y : Nat) : Walk s n y [] s n y 0
  | next {s u : σ} {x y j m t : Nat} {r : Digit} {rs : List Digit}
      (e : Legal r) (h : Walk (f s r) y (value (code s r) x) rs u j m t) :
      Walk s (25*x+r.val) y (r::rs) u j m (cost (code s r)+t)

variable {code f} {s u : σ} {n y j m t k : Nat} {rs : List Digit}
variable {left : Bool} {w : Tape}

theorem execute (g : Plays code f k s left n y w)
    (h : Walk code f s n y rs u j m t) (l : rs.length≤k) :
    ∃ b v, turns (board w) t=board v ∧ Plays code f (k-rs.length) u b j m v := by
  induction h generalizing k left w with
  | stop s n y => exact ⟨left,w,rfl,g⟩
  | @next s u x y j m t r rs e h ih =>
    rw [List.length_cons] at l ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [Plays] at g
      obtain ⟨b,c⟩ := g r x e rfl
      rw [turns.add,(display b e).1,Nat.succ_sub_succ_eq_sub]
      exact ih c (by omega)

theorem lit (b : Bool) (v : Tape) :
    (children (mark b :: v))[2]?=some b := by cases b <;> rfl

def input (left : Bool) (c : Control) (n y : Nat) :=
  Energy.literal 4 ([2] ++ plan left c n y)

theorem bit {x : Nat} {r : Digit} {c : Control}
    (g : Plays code f k s left n y (plan left c n y))
    (h : Walk code f s n y rs u (25*x+r.val) m t)
    (l : rs.length<k) (e : Legal r) :
    let i := input left c n y
    (line source i (stamp i (t+43)))[2]?=some (code u r).showBit := by
  obtain ⟨b,v,j,dv⟩ := execute g h (Nat.le_of_lt l)
  rw [show k-rs.length=(k-rs.length-1)+1 from by omega,Plays] at dv
  have q := (dv r x e rfl).1
  dsimp only
  rw [show t+43=(t+42)+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install,
    turns.add _ t 42,←board,j,(display q e).2]
  exact lit _ _

theorem binary (code : σ → Digit → Op) (f : σ → Digit → σ) (k : Nat) (s : σ) (left : Bool) :
    ∃ c, ∀ n y, let i := input left c n y
      ∀ rs u x m t (r : Digit), Walk code f s n y rs u (25*x+r.val) m t →
      rs.length<k → Legal r →
      (line source i (stamp i (t+43)))[2]?=some (code u r).showBit := by
  obtain ⟨c,g⟩ := existsControl code f k s left
  exact ⟨c, fun n y rs u x m t r => bit (g n y)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
