import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusFresh

/-!
The controls implement a nonlinear face of any two earlier, independently delayed taps.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write Write.Face

/-- Truth table for the incoming line just before rank n. -/
def sourceLine (x : Row) (o : Int) (T t n : Nat) : Tape :=
  fun k => incoming x o T t k n

/-- A fixed restriction of the earlier values to one two-input face.
The third operation input z varies independently. -/
def Conditional (x : Row) (o : Int) (T t n i j : Nat) (δ : Nat → Nat) :=
  ∃w p q c,∀a b z : Bool,∃k<2^(n+1),
    Panel (draw x o T t δ k) w n i j (a ^^ p) (b ^^ q) ∧
    incoming x o T t k n=(c ^^ (a && b)) ∧
    operand x o T t k n=(c ^^ z) ∧
    emitted x o T t k n=((a && b) ^^ z)

variable {x : Row} {o : Int} {T t n i j : Nat}

theorem place (h : Drifted x o T) (l : readyAt x o T n≤t) (δ : Nat → Nat)
    (k : Nat) (e : k<2^n) (b : Bool) :
    ∃r<2^(n+1), (∀i<n,draw x o T t δ r i=draw x o T t δ k i) ∧
      incoming x o T t r n=incoming x o T t k n ∧ operand x o T t r n=b := by
  rw [Nat.pow_succ]
  by_cases a : operand x o T t k n=b
  · exact ⟨k,by omega,fun _ _ => rfl,rfl,a⟩
  refine ⟨k+2^n,by omega,(shifted h l δ k).1,?_,?_⟩
  · unfold incoming Write.line samples Write.control
    rw [Nat.mul_add,←Nat.add_assoc,←interval]
    exact westward h (n:=n) (by omega) _ (by omega)
  have w : operand x o T t (k+2^n) n=(!operand x o T t k n) :=
    (shifted h l _ k).2
  rw [w]
  cases u : operand x o T t k n <;> cases b <;> simp [u] at a ⊢

theorem conditional (h : Drifted x o T) (l : settledAt x o T n≤t)
    (z : Write.parity (sourceLine x o T t n) (2^n)=true)
    (u : i<n) (v : j<n) (a : i≠j) (δ : Nat → Nat) :
    Conditional x o T t n i j δ := by
  have y := readySince l
  have r : since x o T n≤t := Nat.le_trans (since_le (Nat.le_succ _)) y
  obtain ⟨f,g,s⟩ := paired h r δ i u
  obtain ⟨f',g',s'⟩ := paired h r δ j v
  obtain ⟨w,p,q,c,b⟩ := Write.Face.odd g g' s s' u v a z
  refine ⟨w,p,q,c,?_⟩
  intro A B Z
  obtain ⟨k,g₀,v₀,m⟩ := b A B
  obtain ⟨k',g₁,v₁,d,e⟩ := place h (ready y n (by omega)) δ k g₀ (c ^^ Z)
  have q' := d.trans m
  refine ⟨k',g₁,Write.Face.transfer v₀ u v v₁,q',e,?_⟩
  rw [(frame h l k' n (Nat.le_refl _)).2.2.2.2.2,q',e]
  cases c <;> cases A <;> cases B <;> cases Z <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
