import Rule30.CompassGrowthCounterWaveCausal

/-!
Determine the two control rays needed for the lower guard *before*
the write. No counter execution or completed bit is needed. The
auxiliary is fixed by the input launch and its upper neighbor
is blank except for the last incoming odd-distance pulse.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Ruler (frame)
open Pulse (Path)

def tilt (q : Track) := decide (q.aux 0+2*↑(lag q)=tip q+1)

theorem incoming {z : Row} {a w : Int} {T t : Nat} (h : t<T)
    (p : Path z a w true) (d : a+2*(T:Int)=w ∨ a+2*(T:Int)=w+1) :
    frame z t a=z a ∧ frame z t (a+1)=
      (decide (a+2*(T:Int)=w+1) && decide (t+1=T)) := by
  refine ⟨Pulse.hold (fun i l u => p.gap i l (by omega)),?_⟩
  by_cases b : a+1+2*↑t=w
  · rw [decide_eq_true (show a+2*↑T=w+1 by omega),decide_eq_true (show t+1=T by omega)]
    cases t with
    | zero => rw [Ruler.origin,show a+1=w by omega];exact p.first
    | succ t =>
      rw [(Pulse.arrive (Nat.succ_pos _) b p.first
        (fun i l u => p.gap i (by omega) u)).1,p.gap _ (by omega) (by omega)]
      rfl
  have e : a+1+2*↑t<w := by omega
  rw [Pulse.hold (fun i l u => p.gap i (by omega) (by omega)),p.gap _ (by omega) (by omega)]
  by_cases k : t+1=T
  · rw [decide_eq_false (show a+2*↑T≠w+1 by omega)]
    rfl
  simp [k]

variable (x y : Nat)

theorem controls {t : Nat} (h : t<delay x y) :
    let q := layout (x+y)
    let z := onRay x y t
    z (q.aux 0)=odd y ∧
      z (q.aux 0+1)=(tilt q && decide (t+1=delay x y)) := by
  let q := layout (x+y)
  let w := q.d.tip (q.start 0+2*x)
  let a := q.aux 0
  have s : q.finish 0=q.start 0+2*(x+y) := q.size 0
  have e : w=tip q+4*↑y := by unfold w tip Deck.tip;omega
  have k : a+2*↑(delay x y)=w ∨ a+2*↑(delay x y)=w+1 := by
    have m := position q
    change q.aux 0+2*↑(2*y+lag q)=w ∨ q.aux 0+2*↑(2*y+lag q)=w+1
    omega
  have g : (decide (a+2*↑(delay x y)=w+1))=tilt q := by
    unfold tilt
    apply decide_eq_decide.mpr
    change q.aux 0+2*↑(2*y+lag q)=w+1 ↔ _
    omega
  have v : Valid q (y+1) (.move 0 false (q.start 0+2*x)) :=
    ⟨by omega,by omega,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨_,p,b⟩ := passing q y v
  have c := incoming h p k
  change _ ∧ _=(decide (a+2*↑(delay x y)=w+1) && decide (t+1=delay x y)) at c
  rw [g,b] at c
  dsimp only
  rw [preserved x y t _ (Int.le_refl _),preserved x y t _ (by omega)]
  exact c

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
