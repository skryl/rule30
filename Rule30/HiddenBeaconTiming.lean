import Rule30.HiddenBeaconExact

/-!
A fixed receiver can respond to the launch at any unannounced tick.
The comparison with a changed row tests sensitivity; the test does
not supply a Rule 30 program which causes that change.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def base := braid (fun _ => false) 0
def residue (s : Int) (t : Nat) := ((s-t)%26).toNat

theorem position (s : Int) (t : Nat) :
    run base t = field s (t%17) (residue s t) := by
  funext i
  have a := congrFun (idle (fun _ => false) t) (i-t)
  dsimp only [frame,braid,lane] at a
  rw [Int.sub_add_cancel] at a
  rw [base,a,field,lane,clock_mod,residue,
    show (i-s+↑((s-↑t)%26).toNat)%26=(i-↑t)%26 by omega]

theorem single {s : Int} (h : 53≤s) (t : Nat) :
    (∃ u, Alarm (run (flip s (run base t)) u)) ↔
      ¬Hidden (t%17) (residue s t) := by
  rw [position s]
  exact exactly (by omega) (by unfold residue; omega) h

theorem pair {s : Int} {p k : Nat} :
    Pulse (flip (s+2) (flip s (field s p k))) s p k 5 := by
  intro i _
  unfold flip field
  by_cases a : i<s
  · simp [a,show i≠s by omega,show i≠s+2 by omega]
  by_cases b : i-s<3
  · have e : i=s ∨ i=s+1 ∨ i=s+2 := by omega
    rcases e with e|e|e
    · simp [a,e,show s≠s+2 by omega]
    · simp [a,show i≠s by omega,show i≠s+2 by omega,show (i-s).toNat=1 by omega,show (5:Nat).testBit 1=false by decide]
    · rw [decide_eq_true e,if_neg a]
      simp [show i≠s by omega,show (i-s).toNat=2 by omega,show (5:Nat).testBit 2=true by decide]
  have f : (5:Nat).testBit (i-s).toNat=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 5<2^3 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [a,show i≠s by omega,show i≠s+2 by omega,f]

theorem anytime {s : Int} (h : 53≤s) (t : Nat) :
    (∀ i, ¬Alarm (run base i)) ∧
    ∃ u, Alarm (run (flip (s+2) (flip s (run base t))) u) ∧
      68*s-1770 ≤ 10*(u:Int) ∧ 10*(u:Int) ≤ 68*s+3418 := by
  refine ⟨unlit _,?_⟩
  rw [position s]
  exact receives pair (by omega) (by unfold residue; omega) h (Or.inl rfl)

end Rule30.HiddenBeacon
