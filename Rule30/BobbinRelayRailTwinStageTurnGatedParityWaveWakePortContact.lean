import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortAddress

/-!
The initialized register obtains its last bit from the live debit at every width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z : Int} {T s t n : Nat}

theorem room (h : Drifted x o T) (n : Nat) : 1<address x o T n := by
  have u := deep h n
  apply Nat.lt_of_not_ge
  intro e
  have m : (↑(address x o T n) : Int)=1 := by omega
  let r := readyAt x o T n
  have l : T≤r := by unfold r readyAt due;omega
  have g := ((taps h n).2.2.2 r (Nat.le_refl _)).1
  rw [m,interval,Wave.repeats (drifted h l).1 (2^n)] at g
  cases a : rail x o r 1 <;> simp [a] at g

/-- A synchronized receiver, just before the first new write. -/
def Contact (y x : Row) (z o : Int) (t s T n : Nat) (b : Bool) :=
  Drifted y z t ∧ Joined y x z o t s T n ∧ rail y z t (address x o T n)=b

theorem contact (h : Drifted x o T) (l : since x o T (n+1)≤s)
    (m : s%4=t%4) {b : Bool}
    (a : Agrees y x z o t s (edge x o T n))
    (v : rail y z t (↑(edge x o T n)+1)=b) :
    Contact y x z o t s T n b := by
  have e := edge_eq h n
  have q := room h n
  refine ⟨inherited h (Nat.le_trans (bandTime _ _ _ _) l) m a (by omega),
    join h (ready l n (by omega)) ?_,?_⟩
  · rw [show ↑(address x o T n)-1=(↑(edge x o T n) : Int) by omega]
    exact a
  rw [show (↑(address x o T n) : Int)=↑(edge x o T n)+1 by omega]
  exact v

theorem loaded (h : Drifted x o T) {N i j : Nat} (u : i≤N) (v : j≤N)
    (g : Rear.cost j≤i) (n r : Nat) (w : Tape) (c : Bool) :
    Contact (layout x o T n N r w i j c) x (origin N) o (date N r)
      (visit x o T n N r w) T n (pulse i j) := by
  obtain ⟨a,b⟩ := current x o T n N r w
  have e := entry u v g x o (visit x o T n N r w) (edge x o T n) c r
  exact contact h a b e.1 e.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
