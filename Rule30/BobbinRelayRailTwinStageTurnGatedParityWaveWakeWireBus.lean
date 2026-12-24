import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireLaunch

/-!
Independent delays preserve the bijection from frames to all generated words.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Read each tap at its own fixed delay from the frame start. -/
def draw (x : Row) (o : Int) (T t : Nat) (δ : Nat → Nat) (k : Nat) : Tape :=
  fun i => read x o T (t+δ i+4*k) i

variable {x : Row} {o : Int} {T t n : Nat}

theorem shifted (h : Drifted x o T) (l : readyAt x o T n≤t)
    (δ : Nat → Nat) (k : Nat) :
    (∀i<n,draw x o T t δ (k+2^n) i=draw x o T t δ k i) ∧
    draw x o T t δ (k+2^n) n=(!draw x o T t δ k n) := by
  constructor
  · intro i b
    rw [draw,draw,Nat.mul_add,←Nat.add_assoc,←interval]
    exact (roll h (n:=n) (by omega)).1 i b
  rw [draw,draw,Nat.mul_add,←Nat.add_assoc,←interval]
  exact (roll h (n:=n) (by omega)).2

theorem covers (h : Drifted x o T) (l : since x o T n≤t) (δ : Nat → Nat)
    (w : Tape) : ∃k<2^n,∀i<n,draw x o T t δ k i=w i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i g => by omega⟩
  | succ n ih =>
    rw [since] at l
    obtain ⟨k,u,g⟩ := ih (by omega)
    rw [Nat.pow_succ]
    by_cases a : draw x o T t δ k n=w n
    · refine ⟨k,by omega,?_⟩
      intro i e
      rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|y
      · exact a
      exact g i y
    have b := shifted h (t:=t) (n:=n) (by omega) δ k
    refine ⟨k+2^n,by omega,?_⟩
    intro i e
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|y
    · rw [b.2]
      cases u : draw x o T t δ k i <;> cases v : w i <;> simp [u,v] at a ⊢
    rw [b.1 _ y,g _ y]

theorem separated (h : Drifted x o T) (l : since x o T n≤t) (δ : Nat → Nat)
    (j k : Nat) (d : j<k) (e : k<j+2^n) :
    ∃i<n,draw x o T t δ j i≠draw x o T t δ k i := by
  obtain ⟨i,a,m,g⟩ := split (n:=n) (q:=k-j) (by omega) (by omega)
  have u := ready l i a
  have v : due T (period i) (address x o T i)≤t+δ i+4*j := by
    unfold readyAt at u;omega
  have f := (oddShift (taps h i).2.2.2 m _ v).1
  rw [show t+δ i+4*j+period i*(2*m+1)=t+δ i+4*k by
    rw [interval,Nat.mul_assoc,←g];omega] at f
  refine ⟨i,a,?_⟩
  rw [draw,draw,read,read,f]
  cases rail _ _ _ _ <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
