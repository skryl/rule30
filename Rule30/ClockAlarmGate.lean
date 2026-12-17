import Rule30.ClockSelectorBackground

/-!
The last identity packet can deliver an operand to an eight-cell
detector. The check covers every row during one crossing, including
the cases where only part of the detector lies inside the packet.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open Packet Plan.Packed
open ClockSelector (effective)
open ClockSelector.Background (tile sky)
open HiddenTile (Strip)

def mark (k : Nat) := decide (k=2 ∨ k=4 ∨ k=6)

def Hit (x : Row) (i : Int) := ∀ k : Nat, k < 8 → x (i-k) = mark k

/-- The mismatch is certified using only rays at or above the cut. -/
def Safe (x : Row) (j i : Int) := ∀ y : Row, (∀ l, j ≤ l → y l = x l) → ¬Hit y i

def Port (x : Row) (i : Int) := (x i, x i || x (i+1))

def miss (n w d : Nat) : Bool :=
  (List.range 8).any fun k => decide (k ≤ d ∧ d-k < n ∧ w.testBit (d-k) ≠ mark k)

def valid (t n w : Nat) :=
  decide (2 ≤ n ∧ effective w = effective (tile t)) && miss n w (312-t)

def check : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | m+1,t,n,a =>
    let d := loss ((a >>> (n-6)) &&& 63)
    decide (6 ≤ n ∧ d ≤ n) &&
      (List.range 3).all (fun i => valid (t+i) (n-2*i) (evolve a i)) &&
      check m (t+3) (n-d) (evolve (a &&& ones n) 3)

def word (b : Bool) := join 1 456 (Forward.packet 2) (Forward.state b)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem certificate (b : Bool) : check 104 0 460 (word b) = true := by
  cases b <;> decide +kernel

variable {a d m t n : Nat} {x : Row} {j : Int}

theorem miss_sound (ok : miss n a d = true) (h : Has x j n a) :
    Safe x j (j+↑d) := by
  obtain ⟨k,hk,e⟩ := List.any_eq_true.mp ok
  rw [decide_eq_true_eq] at e
  intro y e₁ z
  have v := z k (List.mem_range.mp hk)
  rw [e₁ _ (by omega),show j+↑d-↑k=j+↑(d-k) by omega,←h _ e.2.1] at v
  exact e.2.2 v

theorem valid_sound (ok : valid t n a = true) (h : Has x j n a) :
    Port x j = effective (tile t) ∧ Safe x j (j+↑(312-t)) := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨?_,miss_sound ok.2 h⟩
  rw [←ok.1.2,Port,effective,h 0 (by omega),h 1 (by omega)]
  simp

theorem scan (ok : check m t n a = true) (h : Has (frame x t) j n a)
    (u : Nat) (lo : t≤u) (hi : u<t+3*m) :
    Port (frame x u) j = effective (tile u) ∧ Safe (frame x u) j (j+↑(312-u)) := by
  induction m generalizing t n a with
  | zero => omega
  | succ m ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases early : u<t+3
    · have f := List.all_eq_true.mp ok.1.2 (u-t) (List.mem_range.mpr (by omega))
      have z := h.after (m:=n-2*(u-t)) (u-t) (by omega)
      have q : Has (frame x (t+(u-t))) j (n-2*(u-t)) (evolve a (u-t)) := by
        rw [Ruler.add]
        intro i hi
        rw [frame,show j+↑i+↑(u-t)=j+↑(u-t)+↑i by omega]
        exact z i hi
      rw [show t+(u-t)=u by omega] at q f
      exact valid_sound f q
    let d := loss ((a >>> (n-6)) &&& 63)
    have f := h.three (m:=n-d) ok.1.1.1 (by unfold d;omega)
    apply ih ok.2 _ (by omega) (by omega)
    rw [Ruler.add]
    intro i hi
    rw [frame,show j+↑i+↑(3:Nat)=j+3+↑i by omega]
    exact f i hi

theorem last_packet {b : Bool} (h : Has x j 460 (word b)) (u : Nat) (hu : u<312) :
    Port (frame x u) j = effective (tile u) ∧ Safe (frame x u) j (j+↑(312-u)) := by
  exact scan (certificate b) (by rw [Ruler.origin];exact h) u (by omega) (by omega)

end Rule30.ClockAlarm
