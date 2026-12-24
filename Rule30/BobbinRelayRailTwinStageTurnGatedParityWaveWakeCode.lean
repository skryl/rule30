import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeCheck

/-!
Two lanes over p ticks have at most four to the p possible contents. Sample pairs of lanes separated by whole periods of the western background.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Pair := Bool × Bool

def digit (a : Pair) := 2*a.1.toNat+a.2.toNat
def pack (u : Nat → Pair) : Nat → Nat
  | 0 => 0
  | n+1 => 4*pack u n+digit (u n)

theorem low (a : Pair) : digit a<4 := by
  unfold digit
  cases a.1 <;> cases a.2 <;> decide

theorem bounded (u : Nat → Pair) (p : Nat) : pack u p<4^p := by
  induction p with
  | zero => simp [pack]
  | succ p ih =>
    rw [pack,Nat.pow_succ]
    have l := low (u p)
    omega

theorem literal (a b : Pair) (h : digit a=digit b) : a=b := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨r,s⟩
  cases u <;> cases v <;> cases r <;> cases s <;> revert h <;> decide

theorem unique {p : Nat} {u v : Nat → Pair} (e : pack u p=pack v p) :
    ∀r<p,u r=v r := by
  induction p with
  | zero => intro r l;omega
  | succ p ih =>
    rw [pack,pack] at e
    have l := low (u p)
    have h := low (v p)
    intro r k
    by_cases g : r=p
    · subst r
      exact literal _ _ (by omega)
    exact ih (by omega) r (by omega)

def lane (x : Row) (o : Int) (t : Nat) (d : Int) : Pair :=
  (rail x o t d,rail x o t (d+1))

def word (x : Row) (o : Int) (t p : Nat) (i : Nat) :=
  pack (fun r => lane x o (t+r) (28*↑i)) p

theorem duplicate (x : Row) (o : Int) (t p : Nat) :
    ∃i j : Nat, i<j ∧ j≤4^p ∧
      ∀r<p,lane x o (t+r) (28*↑i)=lane x o (t+r) (28*↑j) := by
  obtain ⟨i,j,l,b,e⟩ := Cascade.duplicate _ (word x o t p) (fun i => bounded _ p)
  exact ⟨i,j,l,b,unique e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
