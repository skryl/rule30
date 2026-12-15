import Rule30.QuickStopTripwireWindowTrigger
import Rule30.QuickStopTripwireResult

/-! The local packet is realized without edits at tick 902.
A separate long witness supports 344 distinct release times when
an intervention is allowed. Neither is an unbounded clock source. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

def witness := Port.seedRow sample

theorem witnessStops :
    First (stop witness) 345 ∧ choice witness 345=.ten ∧ loss witness 345=7644 :=
  checkedStop (board longCheck.1) (upper sample) longCheck.2.1 longCheck.2.2

theorem witnessClock :
    (∀i<7644,run witness i 3=idle i) ∧ (∀i,event (run witness) i ↔ i=7644) := by
  have p := (show Board witness from board longCheck.1).signal witnessStops.1
  rw [witnessStops.2.2] at p
  exact ⟨p.1,p.2.2.2⟩

theorem witnessWindows (j : Nat) (l : j<344) (m : Fin 6) :
    Shows (run witness (22*j)) normal ∧ Release (diagnostic witness m j) (22*j) ∧
    22*j+76<7644 := by
  have h : ∀i<j+2,stop witness i=false := fun i v => witnessStops.1.2 i (by omega)
  exact ⟨prepared (board longCheck.1) h,trigger (board longCheck.1) h m,by omega⟩

private theorem convert {x : Row} {z : Nat} (a : Armed x) (f : Full x z) :
    Shows x (2*(z%2^30)+1) := by
  refine ⟨a.1,?_⟩
  have h : low (move x)/2%2^30=low x%2^30 := by
    apply Twenty.equal_mod (n:=30)
    intro i l
    rw [←Nat.testBit_succ,low_bit _ (by omega),low_bit _ (by omega),move]
    congr 1;omega
  have b : (low (move x)).testBit 0=true := (low_bit _ (i:=0) (by decide)).trans (a.1 0)
  rw [Nat.testBit_zero] at b
  rw [f.lowEq (by decide)] at h
  simp at b
  omega

theorem relayed (w : Data) (b : Bool) :
    Shows (history w b 902) (if b then packet 0 else normal) := by
  have a : Board (lastCopy w b) := board (forceCheck w b).1
  obtain ⟨c,g⟩ := relayCheck w b
  obtain ⟨_,s,f⟩ := checked a.starts.1 (upper _) c
  rw [←g,show 902=704+198 by decide,right]
  exact convert s.1.1 f

theorem fromData (w : Data) :
    Shows (run (firstCopy w) 748) (if w=key then packet 0 else normal) := by
  have h := relayed w (decide (w=key))
  rw [show 902=154+748 by decide,generated] at h
  simpa only [decide_eq_true_eq] using h

theorem actual : Shows (run entry 902) (packet 0) ∧ Release (run entry) 902 := by
  have g := relayed key true
  rw [natural,if_pos rfl] at g
  refine ⟨g,release (by decide) (fun i v => result.2.2.2.2.1 i (by omega)) g ?_⟩
  simp only [run_add]
  exact ordinary _ _

end Rule30.Quick.Stop.Free.Tripwire.Window
