import Rule30.WatchHeadRomReset

/-!
All program choices have the same drive on the lower half-line
as the ordinary alternating source. The small panel at the base
of the program contains separate empty, zero and one indicators.
-/
namespace Rule30.HeadRom
open Ruler (frame)
open HeadPilot (flat q tick alternating)
open Packet (evolve)

theorem socketCell (d : Deck) (t j : Nat) (a : j<419) :
    frame (seed d) t (↑j)=(evolve socket (t%30)).testBit j := by
  have v := Quad.Glider.after (front d) (t%30) (m:=419) (by omega) j a
  rw [Int.zero_add] at v
  rw [reduce (by decide) (reset d) t _ (by omega),v]

theorem drive (d : Deck) (t : Nat) :
    frame (seed d) t 0=decide (t%2=0) ∧
      (frame (seed d) t 0 || frame (seed d) t 1)=true := by
  have g : ∀ i : Fin 30,(evolve socket i.val).testBit 0=decide (i.val%2=0) ∧
      ((evolve socket i.val).testBit 0 || (evolve socket i.val).testBit 1)=true := by
    decide +kernel
  have p : frame (seed d) t 0=(evolve socket (t%30)).testBit 0 := socketCell d t 0 (by decide)
  have r : frame (seed d) t 1=(evolve socket (t%30)).testBit 1 := socketCell d t 1 (by decide)
  have z := g ⟨t%30,by omega⟩
  rw [p,r]
  simp only [show t%30%2=t%2 by omega] at z
  exact z

theorem lower (d : Deck) (t : Nat) (j : Int) (a : j≤0) :
    frame (seed d) t j=frame flat t j := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    by_cases z : j=0
    · rw [z];rfl
    rw [seed,if_pos (by omega),flat,decide_eq_false (by omega)]
  | succ t ih =>
    by_cases z : j=0
    · rw [z,(drive ..).1,alternating _ _ (by omega)]
      simp;omega
    rw [tick,tick,ih _ a,ih _ (by omega)]
    by_cases e : j= -1
    · rw [e,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide]
      unfold localRule
      have f : (frame flat t 0 || frame flat t 1)=true := by
        rw [alternating _ _ (by decide),alternating _ _ (by decide),Bool.or_eq_true]
        simp only [decide_eq_true_iff]
        omega
      rw [f,←ih 0 (by decide),(drive ..).2]
    rw [ih _ (by omega)]

theorem stream (d : Deck) (s : Nat) (j : Int) (h : j≤q.source) :
    live d s j=q.stream s j := by
  rw [HeadPilot.reference,live,lower _ _ _ (by change j≤ -2 at h;omega)]

def signals (x : Row) := (x 12,x 14,x 202)

def panel (s : Nat) :=
  let y := evolve socket ((32*s+1)%30)
  (y.testBit 12,y.testBit 14,y.testBit 202)

theorem visible (d : Deck) (s : Nat) : signals (live d s)=panel (s%15) := by
  rw [signals,panel,live,show (32*(s%15)+1)%30=(32*s+1)%30 by omega]
  rw [show frame (seed d) (32*s+1) 12=_ from socketCell d _ 12 (by decide),
    show frame (seed d) (32*s+1) 14=_ from socketCell d _ 14 (by decide),
    show frame (seed d) (32*s+1) 202=_ from socketCell d _ 202 (by decide)]

end Rule30.HeadRom
