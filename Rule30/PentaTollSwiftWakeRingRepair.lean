import Rule30.PentaTollSwiftWakeRingTwice

/-!
The two unmasked reports are sensitive to each successive point
of the measured transfer. Reversing the control or the local XOR
output alone has the same effect at that arrival. With the earlier
source reversed, restoring the corresponding control or output
restores the original sample. These are separate comparisons.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
set_option Elab.async false
set_option maxHeartbeats 2200000

def altered (x : Nat → Row) (t : Nat) (i : Int) (u : Nat) :=
  channels (run (invert (x t) i) (u-t)) 0

theorem samples (b m h : Bool) :
    channels (played b m (arrival h)) 0=(false,(b ^^ m) ^^ h) :=
  (truth b m h).2.2.2.2.2.2.1

theorem path (b m h : Bool) :
    let x := played b m
    let t := turn h
    let r := upper h
    let u := arrival h
    let other := channels (played b (!m) u) 0
    run (invert (x t) (r-2)) 1 (r-1)=played b (!m) (t+1) (r-1) ∧
    altered x t (r-2) u=other ∧ altered x (t+1) (r-1) u=other := by
  have order : 722≤turn h := by cases h <;> decide
  have v := sensitive (trial b m) (turn h-722) (r:=upper h) (by cases h <;> decide)
  unfold Sensitive at v
  dsimp only at v
  let d := (-9-(upper h-1)).toNat
  have e : turn h-722+1+d=arrival h-722 := by cases h <;> decide
  have w : turn h-722+1=turn h+1-722 := by omega
  change run (invert (played b m (turn h)) (upper h-2)) 1 (upper h-1)=
      (!run (trial b m) (turn h-722+1) (upper h-1)) ∧
    channels (run (invert (played b m (turn h)) (upper h-2)) (1+d)) 0=
      ((channels (run (trial b m) (turn h-722+1+d)) 0).1,
      !(channels (run (trial b m) (turn h-722+1+d)) 0).2) ∧
    channels (run (invert (run (trial b m) (turn h-722+1)) (upper h-1)) d) 0=
      ((channels (run (trial b m) (turn h-722+1+d)) 0).1,
      !(channels (run (trial b m) (turn h-722+1+d)) 0).2) at v
  rw [e,w,←played,←played,samples] at v
  have p := (truth b m h).2.2.2.2.2.1
  have q := (truth b (!m) h).2.2.2.2.2.1
  have opposite : ((b ^^ !m) ^^ h)=(!((b ^^ m) ^^ h)) := by
    cases b <;> cases m <;> cases h <;> decide
  dsimp only
  rw [q,opposite,samples,opposite,altered,altered,
    show arrival h-turn h=1+d by cases h <;> decide,
    show arrival h-(turn h+1)=d by cases h <;> decide]
  rw [p] at v
  exact v

theorem natural (b h : Bool) :
    let x := run (row b)
    let t := turn h
    let r := upper h
    x 722 (-607)=(!b) ∧ x t (r-23)=b ∧ x t (r-2)=b ∧ x t (r-1)=false ∧
    x t r=h ∧ x (t+1) (r-1)=(b ^^ h) ∧ channels (x (arrival h)) 0=(false,b ^^ h) ∧
      (alarm (x (arrival h)) 0 ↔ b≠h) := by
  have g := truth b false h
  have a : 722≤turn h := by cases h <;> decide
  have u : 722≤arrival h := by cases h <;> decide
  dsimp only at g
  rw [Bool.xor_false,ordinary _ (Nat.le_refl _),ordinary _ a,
    ordinary _ (show 722≤turn h+1 by omega),ordinary _ u] at g
  exact g

theorem exchange (b : Bool) :
    channels (run (row b) 1875) 0=(false,b) ∧
    channels (run (row b) 1895) 0=(false,!b) ∧
    channels (played b true 1875) 0=(false,!b) ∧
    channels (played b true 1895) 0=(false,b) := by
  have a := (natural b false).2.2.2.2.2.2.1
  have d := (natural b true).2.2.2.2.2.2.1
  have g := samples b true false
  have h := samples b true true
  rw [Bool.xor_false] at a
  rw [Bool.xor_true] at d
  rw [Bool.xor_true,Bool.xor_false] at g
  rw [Bool.xor_true,Bool.xor_true,Bool.not_not] at h
  exact ⟨a,d,g,h⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring.Example
