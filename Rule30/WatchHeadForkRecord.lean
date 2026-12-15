import Rule30.WatchHeadFork

/-! The adapter restores itself on every positive beat. A nearby
physical register alternates, retaining the parity of the number of
already consumed beats. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

open HeadLift (belt)

def state (odd : Bool) := if odd then 212 else 196
def Saved (x : Row) (j : Int) (odd : Bool) := Has x (j-10) 10 (state odd)

def strip (odd : Bool) : Nat → Nat
  | 0 => state odd
  | t+1 => evolve (join 1 10 (strip odd t) (belt (8+t))) 1 &&& ones 10

variable {x : Row} {j : Int} {n : Nat} {q odd : Bool}

theorem nextStrip (odd : Bool) (u : Fin 15) (v : Fin 4)
    (e : fits (8+u.val) v.val=true) :
    agree 10 (evolve (join 1 10 (strip odd u.val) v.val) 1)
      (strip odd (u.val+1))=true := by
  revert e
  decide +revert +kernel

theorem stripEnd (odd : Bool) : strip odd 15=state (!odd) := by
  cases odd <;> decide +kernel

theorem Saved.gate (s : Saved x j odd) : Gate x j := by
  intro i h
  have e : ∀ b : Bool,∀ k : Fin 4,(state b).testBit (6+k.val)=(3:Nat).testBit k.val := by
    decide +kernel
  rw [←e odd ⟨i,h⟩,s _ (by omega)]
  congr 1
  dsimp only
  omega

theorem Saved.bit (s : Saved x j odd) : x (j-6)=odd := by
  rw [show j-6=j-10+↑(4:Nat) by omega,←s _ (by decide)]
  cases odd <;> rfl

theorem Saved.restore (s : Saved x j odd) (h : Countdown x j (n+1) q) :
    Saved (frame x 15) j (!odd) := by
  have e (r : Nat) (l : r≤15) :
      Has (frame x r) (j-10) 10 (strip odd r) := by
    induction r with
    | zero => rw [origin];exact s
    | succ r ih =>
      let f (i : Nat) := frame x r (j+↑i)
      let v : Fin 4 := ⟨pack f 2,pack_lt f 2⟩
      have a : Has (frame x r) j 2 v.val := by
        intro i b
        simp [v,f,pack_bit,b]
      have c := nextStrip odd ⟨r,by omega⟩ v
        ((fits_iff a (Nat.le_refl _)).mpr (h.wait r (by omega)))
      have d : Has (frame x r) (j-10) 12 (join 1 10 (strip odd r) v.val) :=
        (ih (by omega)).append (by rw [show j-10+↑(10:Nat)=j by omega];exact a)
      rw [add]
      exact (Quad.Glider.after d 1 (m:=10) (by decide)).replace (Nat.le_refl _) c
  unfold Saved
  rw [←stripEnd]
  exact e 15 (Nat.le_refl _)

theorem replay (s : Saved x j false) (h : Countdown x j n q) (r : Nat) (l : r≤n) :
    Saved (frame x (15*r)) j (decide (r%2=1)) ∧
    Countdown (frame x (15*r)) j (n-r) q := by
  induction r with
  | zero =>
    rw [Nat.mul_zero,origin,Nat.sub_zero]
    exact ⟨s,h⟩
  | succ r ih =>
    obtain ⟨e,g⟩ := ih (by omega)
    rw [show n-r=n-(r+1)+1 by omega] at g
    rw [show 15*(r+1)=15*r+15 by omega,add,
      show decide ((r+1)%2=1)=(!decide (r%2=1)) by
        by_cases v : r%2=1
        · simp [v,show (r+1)%2=0 by omega]
        simp [v,show (r+1)%2=1 by omega]]
    exact ⟨e.restore g,g.next⟩

end Rule30.HeadFork
