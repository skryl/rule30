import Rule30.CompassQueueFlareProbeStart

/-! The actual sampled cell seeds every subsequent switch operation,
with no reset. The fixed alarm reads the final state. -/
namespace Rule30.ForwardLoom.Switch.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

variable (w : Tape) (x : Row) (t : Nat)

def startState := value (run x t (pin w))
def outcome := w.foldl act (startState w x t)

theorem report (e : Enough w t) :
    (outcome w x t=.first → first (board w x t) (due w t+16)) ∧
    (outcome w x t≠.first → ¬rings (board w x t)) := by
  have a := result (w:=w) (x:=loaded w (run x t)) (b:=startState w x t)
    (advance w (run x t)).1
  rw [←transfer _ _ _ e] at a
  constructor
  · intro h
    rw [due,Nat.add_assoc]
    exact first.shift (a.1 h) (dark _ _ _ e)
  rintro h ⟨s,f⟩
  by_cases l : s<t+15
  · exact dark _ _ _ e _ l f
  exact a.2 h ⟨s-(t+15),by rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩

theorem answer (e : Enough w t) :
    Prefix.alarm.eventually (board w x t) ↔ outcome w x t=.first := by
  rw [Prefix.hears]
  have a := report w x t e
  by_cases h : outcome w x t=.first
  · exact iff_of_true (a.1 h).rings h
  exact iff_of_false (a.2 h) h

theorem observe (u v : List Command) (e : Enough (build (u++v)) t) :
    let a := build (u++v)
    let i := atSite (front (coast a.length) (build v))
    let y := run (board a x t) (t+15+312*u.length)
    y (i+4)=decide (u.foldl applyTo (startState a x t)=.first) ∧
    y (i+2)=decide (u.foldl applyTo (startState a x t)=.third) := by
  dsimp only
  rw [run_add,transfer _ _ _ e]
  exact Switch.observe u v (b:=startState (build (u++v)) x t) (advance _ _).1

theorem contacted :
    run (board w x t) t (pin w)=run x t (pin w) :=
  kept _ _ _ _ _ (by omega)

theorem crossing (i : Int) (h : pin w≤i) :
    sampleRow w x i=x i := by
  rw [sampleRow,Toggle.join,if_neg (by dsimp [Toggle.ray];dsimp [pin,contact,atSite,site] at h;omega),
    high _ _ _ h]

theorem common (y : Row) (i : Int) (h : i<pin w) :
    sampleRow w x i=sampleRow w y i := by
  rw [sampleRow,sampleRow,Toggle.join,Toggle.join,low _ x y _ h]

theorem flip (y : Row) (r : Rightmost y x (pin w)) :
    Copy.flip (sampleRow w x) (pin w)=sampleRow w y := by
  funext i
  rw [Copy.flip]
  rcases Int.lt_trichotomy i (pin w) with l|l|l
  · rw [if_neg (by omega)]
    exact common _ _ _ _ l
  · rw [l,if_pos rfl,crossing _ _ _ (by omega),crossing _ _ _ (by omega)]
    exact (Bool.eq_not_of_ne r.1).symm
  rw [if_neg (by omega),crossing _ _ _ (by omega),crossing _ _ _ (by omega)]
  exact (r.2 i l).symm

end Rule30.ForwardLoom.Switch.Probe
