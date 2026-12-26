import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkShortStep

/-!
Sixty-four complete cycles take each lane to the next assignment-
matched lane. Chaining these 32 physical pieces gives a return at
137216 turns. A return of the 27 sites suffices. The whole Rule 30
row need not repeat.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000

theorem reindex : ∀(i : Fin 27) (j : Fin 256),
    bit 256 landed i.val j.val=bit 256 bundle i.val ((j.val+8)%256) := by
  decide +kernel

variable {ds : List Op} {j n : Nat}

theorem sweep {x : Nat} (a : Track ds (n+67) x j)
    (b : j<256) (l : 1≤n) (p : n%67=66) (k : Nat) (h : k≤67) :
    Track ds (n+67-k) (wind x k) j := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have q := ih (by omega)
    rw [show n+67-k=n+67-(k+1)+1 by omega] at q
    have e := step q b (by omega)
    rw [show (n+67-(k+1)+1)%67=66-k by omega] at e
    exact e

theorem laps (k : Nat) {x : Nat} (a : Track ds (n+67*k) x j)
    (b : j<256) (l : 1≤n) (p : n%67=66) :
    Track ds n (rounds x k) j := by
  induction k generalizing x with
  | zero => simpa [rounds] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at a
    have e := sweep a b (by omega) (by omega) 67 (by decide)
    rw [Nat.add_sub_cancel] at e
    have g := ih e
    rw [rounds]
    cases r : wind x 67 <;> rw [r] at g <;> exact g

theorem sectionStep (a : Track ds (n+4288) bundle j)
    (b : j<256) (l : 1≤n) (p : n%67=66) :
    Track ds n bundle ((j+8)%256) := by
  have h := laps (n:=n) 64 a b l p
  rw [verified] at h
  intro i li
  exact (reindex ⟨i,li⟩ ⟨j,b⟩).symm.trans (h _ li)

theorem bridge (k : Nat) (a : Track ds (n+4288*k) bundle j)
    (b : j<256) (l : 1≤n) (p : n%67=66) :
    Track ds n bundle ((j+8*k)%256) := by
  induction k generalizing j with
  | zero => simpa [Nat.mod_eq_of_lt b] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at a
    have h := ih (sectionStep a b (by omega) (by omega)) (by omega)
    rw [show (j+8*(k+1))%256=((j+8)%256+8*k)%256 by omega]
    exact h

theorem cycle (k : Nat) (a : Track ds (n+137216*k) bundle j)
    (b : j<256) (l : 1≤n) (p : n%67=66) :
    Track ds n bundle j := by
  rw [show n+137216*k=n+4288*(32*k) by omega] at a
  have e := bridge (32*k) a b l p
  rwa [show (j+8*(32*k))%256=j by omega] at e

def distance (d : Nat) := 137216*d+137215

theorem start (d : Nat) (u v z : Bool) :
    Track (ops u v z) (gap d) bundle (lane u v z) := by
  intro i l
  exact (values u v z ⟨i,l⟩).trans (arrived _ _ _ _ _ (by omega)).symm

theorem exactBlock (d : Nat) (u v z : Bool) (i : Nat) (l : i<27) :
    cell (ops u v z) (distance d) i=literal u v z i := by
  have e := start d u v z
  have g : gap d=distance d+137216*(65535*(d+1)) := by
    rw [gap,periodBound,distance]
    omega
  rw [g] at e
  have b := lanes u v z
  have h := cycle _ e (by omega) (by unfold distance;omega) (by unfold distance;omega)
  have f := (h (26-i) (by omega)).symm.trans (values u v z ⟨26-i,by omega⟩)
  dsimp only at f
  rwa [show 26-(26-i)=i by omega] at f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
