import Rule30.BobbinLogicReturnCyclerTwinLamp

/-!
A finite compilation with a common pair of control words for all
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

def Positive := ∀s r, 0 < (code s r).scale

variable {code f} {s u : σ} {n y j m t k : Nat} {rs : List Digit}
variable {left : Bool} {w : Tape}

theorem lower (k z : Nat) :
    25^(k+1)*z=25*(25^k*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 25,Nat.mul_assoc]

theorem execute (a : Positive code) (g : Plays code f k s left n y w)
    (h : Walk code f s n y rs u j m t) (l : rs.length≤k) {z : Nat} (p : 0<z) :
    ∃ b v z', 0<z' ∧
      turns (board left (25^k*z) w) t=board b (25^(k-rs.length)*z') v ∧
      Plays code f (k-rs.length) u b j m v := by
  induction h generalizing k left w z with
  | stop s n y => exact ⟨left,w,z,p,rfl,g⟩
  | @next s u x y j m t r rs e h ih =>
    rw [List.length_cons] at l ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [Plays] at g
      obtain ⟨b,c⟩ := g r x e rfl
      rw [lower,turns.add,(display b e _).1,Nat.succ_sub_succ_eq_sub,
        Nat.mul_left_comm (multiplier left (code s r)) (25^k)]
      have d : 0<multiplier left (code s r) := by
        cases left
        · exact Nat.zero_lt_succ _
        · exact a s r
      exact ih c (by omega) (Nat.mul_pos d p)

theorem lit (left : Bool) (o : Op) (n : Nat) (p : 0<n) (v : Tape) :
    (children (Reel.ticks (mark o.showBit) (portion left n) ++ v))[2]?=some o.showBit := by
  have e : 0<portion left n := by
    cases left
    · exact Nat.mul_pos (by decide) p
    · exact p
  cases h : portion left n with
  | zero => omega
  | succ k => cases o.showBit <;> rfl

def input (k : Nat) (left : Bool) (c d : Tape) (n y : Nat) :=
  Energy.literal 4 (reserve left (25^k) ++ layout left c d n y)

theorem bit (a : Positive code) {x : Nat} {r : Digit} {c d : Tape}
    (g : Plays code f k s left n y (layout left c d n y))
    (h : Walk code f s n y rs u (25*x+r.val) m t)
    (l : rs.length<k) (e : Legal r) :
    let i := input k left c d n y
    (line source i (stamp i (t+43)))[2]?=some (code u r).showBit := by
  obtain ⟨b,v,z,p,j,dv⟩ := execute a g h (Nat.le_of_lt l) (z:=1) (by decide)
  rw [Nat.mul_one,show k-rs.length=(k-rs.length-1)+1 from by omega,lower] at j
  rw [show k-rs.length=(k-rs.length-1)+1 from by omega,Plays] at dv
  have q := (dv r x e rfl).1
  dsimp only
  rw [show t+43=(t+42)+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install,
    turns.add _ t 42]
  unfold board at j
  rw [j,←board,(display q e _).2]
  exact lit b (code u r) _ (Nat.mul_pos (Nat.pow_pos (by decide)) p) _

theorem binary (a : Positive code) (f : σ → Digit → σ) (k : Nat) (s : σ) (left : Bool) :
    ∃ c d, ∀ n y, let i := input k left c d n y
      ∀ rs u x m t (r : Digit), Walk code f s n y rs u (25*x+r.val) m t →
      rs.length<k → Legal r →
      (line source i (stamp i (t+43)))[2]?=some (code u r).showBit := by
  obtain ⟨c,d,g⟩ := existsControl code f k s left
  exact ⟨c,d, fun n y rs u x m t r => bit a (g n y)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
