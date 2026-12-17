import Rule30.HiddenSparkLaunch

/-!
The detector reads 1100110 at fixed sites 2 through 8. No timing
input is needed. Moving the installation ten sites farther east
delivers the same word after one more symbol passes.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open HiddenBeacon (Word)
open Ruler (frame)

variable {a b : Bool}

set_option maxHeartbeats 3000000 in
theorem shows : ∀ b, ∀ i : Fin (table b 50).count,
    28≤(table b 50).width i.val ∧ ((table b 50).value i.val >>> 21)%2^7=51 := by
  decide +kernel

theorem signed (w : Data) (n : Nat) :
    Word (run (seed w true true) (date n+50)) (site n-7) := by
  obtain ⟨i,l,v⟩ := ((travel w n).strip 50 (by decide)).2
  obtain ⟨m,e⟩ := shows _ ⟨i,l⟩
  dsimp only at m e
  rw [←Ruler.add] at v
  intro k h
  rw [← e,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true h,Bool.true_and,
    show site n-7+↑k= -78*(n:Int)-78+↑(21+k:Nat)+↑(date n+50:Nat) by unfold site date;omega,
    ←frame]
  exact v _ (by omega)

theorem dark (w : Data) (h : (a && b)=false) (t : Nat) (j : Int) (l : j≤2) :
    ¬Word (run (seed w a b) t) j := by
  intro e
  apply HiddenBeacon.quiet (labels w) (t%17) (j-t)
  intro k r
  rw [← quiet w h _ _ (by omega),frame,show j-↑t+↑k+↑t=j+↑k by omega]
  exact e k r

def move (m : Nat) (x : Row) (i : Int) := x (i-10*↑m)
def input (m : Nat) (w : Data) (a b : Bool) := move m (seed w a b)
def hit (x : Row) := Word x 2
def report (m : Nat) := date (11+m)+50

theorem moved (m : Nat) (x : Row) (t : Nat) (i : Int) :
    run (move m x) t i=run x t (i-10*↑m) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem alarm (m : Nat) (w : Data) :
    hit (run (input m w true true) (report m)) := by
  intro i l
  rw [input,moved,show 2+↑i-10*↑m=site (11+m)-7+↑i by unfold site;omega]
  exact signed w (11+m) i l

theorem silent (m : Nat) (w : Data) (h : (a && b)=false) (t : Nat) :
    ¬hit (run (input m w a b) t) := by
  intro e
  apply dark w h t (2-10*↑m) (by omega)
  intro i l
  have z := e i l
  rwa [input,moved,show (2:Int)+↑i-10*↑m=2-10*↑m+↑i by omega] at z

theorem detects (m : Nat) (w : Data) (a b : Bool) :
    (∃ t, hit (run (input m w a b) t)) ↔ (a && b)=true := by
  constructor
  · rintro ⟨t,e⟩
    cases h : a && b
    · exact False.elim (silent m w h t e)
    · rfl
  intro e
  obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨_,alarm m w⟩

end Rule30.HiddenSpark
