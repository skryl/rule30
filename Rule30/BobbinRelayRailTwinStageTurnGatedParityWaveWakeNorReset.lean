import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNor

/-!
The NOR register reaches periodic operation after one forcing reset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- At offset three the resident bit b is clocked by a physical NOR. -/
def Reset (a b : Tape) (T : Nat) := ∀t≥T,b (t+1)=(!(a t || b t))

def Dry (a b : Tape) (T : Nat) := ∀t≥T, ¬ (a t=true ∧ b t=true)

variable {a b : Tape} {T p t : Nat}

theorem settled (h : Anti a T p) (g : Reset a b T) :
    Cycle b (T+p+1) (2*p) := by
  obtain ⟨s,u,v,l⟩ : ∃s,T≤s ∧ s≤T+p ∧ a s=true := by
    cases e : a T with
    | true => exact ⟨T,by omega,by omega,e⟩
    | false => exact ⟨T+p,by omega,by omega,by rw [h _ (by omega),e];rfl⟩
  intro t w
  have r : s+1≤t := by omega
  clear w
  induction r with
  | refl =>
    rw [show s+1+2*p=s+2*p+1 by omega,g _ (by omega),g _ u,repeats h _ u,l]
    rfl
  | @step t z ih =>
    have j : T≤t := Nat.le_trans (Nat.le_trans u (Nat.le_succ _)) z
    rw [show t+1+2*p=t+2*p+1 by omega,g _ (by omega),g _ (by omega),repeats h _ (by omega),ih]

theorem lookup (h : Cycle a T p) (l : T≤t) (i : Nat) :
    a (t+p*i)=a t := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem bound (h : Cycle a T p) (g : Cycle b T p) (q : 0<p)
    (u : T≤t) {x y : Bool} {s : Nat} (v : t≤s)
    (c : a s=x) (d : b s=y) :
    ∃r,t≤r ∧ r<t+p ∧ a r=x ∧ b r=y := by
  let r := t+(s-t)%p
  have w : r+p*((s-t)/p)=s := by unfold r;rw [Nat.add_assoc,Nat.mod_add_div];omega
  refine ⟨r,by unfold r;omega,by unfold r;have := Nat.mod_lt (s-t) q;omega,?_,?_⟩
  · rw [←lookup h (show T≤r by unfold r;omega) ((s-t)/p),w,c]
  rw [←lookup g (show T≤r by unfold r;omega) ((s-t)/p),w,d]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
