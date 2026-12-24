import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeStep

/-!
A single pair of rows separated by p ticks decides which prefix has stabilized, once the allowed settling interval has elapsed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def due (T p n : Nat) := T+n*p

def Prefix (x : Row) (o : Int) (t p n : Nat) :=
  ∀i : Int, -1≤i → i≤↑n → Regular x o i t p

variable {x : Row} {o : Int} {p T t : Nat}

theorem progress (t p d : Nat) : due t p (d+1)=due t p d+p := by
  rw [due,due,Nat.succ_mul,Nat.add_assoc]

theorem earlier {i j : Nat} (l : i≤j) : due T p i≤due T p j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right p l) T

theorem disjoint {d : Int} (a : Toggle x o d T p) (u : T≤t) :
    changed x o p t d=true := by
  rw [changed,(a t u).1]
  cases rail x o t d <;> rfl

theorem checked (h : Drifted x o T) (l : 0<p) (m : p%4=0)
    (n : Nat) (e : due T p n≤t)
    (same : ∀i : Nat,0<i → i≤n → changed x o p t i=false) :
    Prefix x o (due T p n) p n := by
  induction n with
  | zero =>
    intro d f g
    rw [due,Nat.zero_mul,Nat.add_zero]
    rcases (show d= -1 ∨ d=0 by omega) with rfl|rfl
    · exact (start h p m).1
    exact (start h p m).2
  | succ n ih =>
    rw [progress] at e ⊢
    have b := ih (by omega) (fun i u v => same i u (by omega))
    intro d f g
    by_cases a : d≤↑n
    · exact delay (b d f a) (by omega)
    have u := two (d:=d) (b _ (by omega) (by omega)) (b _ (by omega) (by omega)) l
    rcases u with w|w
    · exact w
    have s := same (n+1) (by omega) (Nat.le_refl _)
    rw [show ↑(n+1 : Nat)=d by omega,disjoint w e] at s
    contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
