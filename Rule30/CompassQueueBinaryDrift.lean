import Rule30.CompassQueueBinaryPath
import Rule30.Locality

/-! On any ultimately periodic western medium, both ends of the Binary
data rays escape to the east, even if the tape grows without bound.
This concerns the direct tap addresses, not equivalent signals or copies.
The period cutoff is the last allowed *left* endpoint of a comparison. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Drift
open Fast (Clock)
open Pulse (Word)

def West (x : Row) (b p : Int) := 0<p ∧ ∀ i≤b, x (i+p)=x i

variable {x : Row} {b p : Int}

theorem inherited (h : West x b p) (t : Nat) (i : Int) (hi : i+t≤b) :
    run x t (i+p)=run x t i := by
  induction t generalizing i with
  | zero => exact h.2 _ (by omega)
  | succ t ih =>
    rw [run,Rule30.step,Rule30.step,show i+p-1=i-1+p by omega,show i+p+1=i+1+p by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem rightmost {i : Int} {t : Nat} (h : West x b p)
    (v : Rightmost (Ruler.frame x t) x i) : b<i+2*(t:Int) := by
  apply Int.lt_of_not_ge
  intro e
  have pos := h.1
  have g := v.2 (i+p) (by omega)
  rw [Ruler.frame,show i+p+↑t=i+↑t+p by omega,inherited h _ _ (by omega),h.2 i (by omega)] at g
  exact v.1 g

variable {c : Clock} {k n : Nat} {w : Word}

theorem tap (h : West c.x b p) (r : Nat) : b<c.tap r+2*↑(c.P*2^r) :=
  rightmost h (c.change r)

theorem reserve (k : Nat) (w : Word) :
    2*2^(k+w.length)+3*2^k≤age k w := by
  rw [age,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm 2 (2^k),Nat.mul_assoc,
    Nat.mul_comm 3,←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by have := (bounds w).1;omega)

def position (c : Clock) (n r : Nat) : Int := c.tap r+↑(c.P*n)

theorem envelope (h : West c.x b p) (e : c.E+n=age k w) (r : Nat) (l : r≤k+w.length) :
    b-↑(c.P*c.E)+↑(3*(c.P*2^k))<position c n r := by
  have a := tap h r
  have f := Nat.pow_le_pow_right (by decide : 0<2) l
  have d : 2*2^r+3*2^k≤c.E+n := by rw [e];have := reserve k w;omega
  have g := Nat.mul_le_mul_left c.P d
  rw [Nat.mul_add,Nat.mul_left_comm c.P 2,Nat.mul_left_comm c.P 3,Nat.mul_add] at g
  unfold position
  omega

theorem escape (h : West c.x b p) (z : Int) :
    ∃ K,∀ k≥K,∀ n (w : Word),c.E+n=age k w →
      ∀ r≤k+w.length,z<position c n r := by
  refine ⟨(z-b+↑(c.P*c.E)).toNat,?_⟩
  intro k l n w e r a
  have y := Nat.lt_two_pow_self (n:=k)
  have o : 2^k≤c.P*2^k := Nat.le_mul_of_pos_left _ c.positive
  have u := envelope h e r a
  omega

/-- No bounded delay can deliver a newly changed direct data tap to
any fixed receiver for arbitrarily late commands. Even simultaneous
edits at all the current addresses are then outside its causal cone. -/
theorem delay (h : West c.x b p) (z : Int) (W : Nat) :
    ∃ K,∀ k≥K,∀ n (w : Word),c.E+n=age k w →
      ∀ y : Row,(∀ i,run c.x (c.P*n) i≠y i → ∃ r≤k+w.length,i=position c n r) →
        ∀ s≤W,∀ i≤z,run c.x (c.P*n+s) i=run y s i := by
  obtain ⟨K,f⟩ := escape h (z+↑W)
  refine ⟨K,?_⟩
  intro k l n w e y g s o i u
  rw [run_add]
  apply light_cone
  intro j _ r
  apply Classical.byContradiction
  intro a
  obtain ⟨q,t,bj⟩ := g j a
  have := f k l n w e q t
  omega

open Flare.Focus.Path (live state)

/-- Both outer addresses at genuine launches, and along each of their
rays thereafter. No assumption on the successive tape lengths. -/
theorem endpoints (h : West c.x b p) (z : Int) (prog : CTS.Program) (u : Word)
    (start : c.E=age 0 u) :
    ∃ K,∀ k≥K,live prog u (k+1) →
      let n := elapsed prog u k
      let m := (state prog u k).tape.length
      ∀ s : Nat,z<position c n (k+1)+↑s ∧ z<position c n (k+m)+↑s := by
  obtain ⟨K,f⟩ := escape h z
  refine ⟨K,?_⟩
  intro k l act
  have e := (reaches (p:=prog) (k:=k) start (fun i d => act i (by omega))).2.1
  have len : 0<(state prog u k).tape.length := List.length_pos_iff.mpr (act k (by omega))
  have v := f k l _ _ e
  have a := v (k+1) (by omega)
  have g := v _ (Nat.le_refl _)
  dsimp only
  intro s
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Drift
