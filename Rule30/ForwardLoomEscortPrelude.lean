import Rule30.ForwardLoomEscortBack

/-! Insert complementary tests. They give a fixed unit score
and room for the stationary detector during an arbitrary prelude. -/
namespace Rule30.ForwardLoom.Escort
open HiddenTile Weave
open Scale (detector pin start wire)

theorem hidden {x : Row} {j : Int} {bs : List Block} {p : Nat}
    (h : Cold x j p bs) (r : 0<j) (l : j-↑(width bs)≤ -23) : ¬detector.fires x := by
  intro f
  apply Scale.noKey h (q:=0) r (by omega)
  apply Scale.last
  have z := (Scale.fires x 0).mp f
  simpa only [Ruler.origin,Int.natCast_zero,Int.sub_zero,Int.zero_sub] using z

theorem clear {x : Row} {t u p : Nat} {j : Int} {bs : List Block}
    (h : Cold (run x t) j p bs) (r : 1402*↑t<j) (l : j-↑(width bs)≤ -23)
    (g : u≤t) : ¬detector.fires (run x u) := by
  induction t generalizing bs j p with
  | zero =>
    rw [show u=0 by omega]
    exact hidden h (by omega) l
  | succ t ih =>
    by_cases a : u=t+1
    · rw [a]
      exact hidden h (by omega) l
    cases bs with
    | nil => rw [width] at l;omega
    | cons b bs =>
      have z : span b≤1401 := by cases b <;> decide
      rw [width] at l
      rw [run] at h
      exact ih (previous h) (by omega) (by omega) (by omega)

def guard : Nat → Script → Script
  | 0, w => w
  | n+1, w => some false::some true::guard n w

theorem balance (w : Script) (s : Bool) (n : Nat) :
    score (guard n w) s=n+score w s ∧ trials (guard n w)=2*n+trials w := by
  induction n with
  | zero => simp [guard]
  | succ n ih =>
    have a : points (some false) s+points (some true) s=1 := by cases s <;> decide
    simp only [guard,score,update,trials]
    omega

theorem distance (w : Script) (t : Nat) : 1402*↑t<start (guard t w) := by
  have z := (Scale.layout (guard t w) 0).1
  rw [pin,(balance w true t).2] at z
  omega

def key (w : Script) (t : Nat) := pin (guard t w)

def targetRow (w : Script) (k t : Nat) (x : Row) := board x (guard t w) (k+t)

theorem outcome (w : Script) (k t : Nat) (x : Row) :
    detector.eventually (targetRow w k t x) ↔ score w (x (key w t))<k := by
  rw [targetRow,result,(balance ..).1,key]
  omega

theorem dark {x : Row} (w : Script) (k t : Nat) (y : Row)
    (e : run x t=targetRow w k t y) {u : Nat} (l : u≤t) :
    ¬detector.fires (run x u) := by
  have z : Cold (run x t) (start (guard t w)) 17 (wire (guard t w) (k+t)) := by
    rw [e];exact (ready ..).1.1
  apply clear z (distance w t) _ l
  rw [Scale.geometry,Scale.stop]
  omega

end Rule30.ForwardLoom.Escort
