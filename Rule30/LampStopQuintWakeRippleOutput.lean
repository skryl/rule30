import Rule30.LampStopQuintWakeRippleAlarm

/-!
An explicit row with two fixed periodic tails. All sum digits and
the final carry are available on exactly the orbit observed by
the detector. Even the western part up to and including site zero
is independent of every operand and the incoming carry.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
open Meet.Filter (AtPort close cutoff First translated rings hit)
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {x y : Row} {c : Bool} {n t : Nat} {w : List Digit}

def seed (c : Bool) := Wake.board 0 true (if c then 1 else 0)

theorem prepared (c : Bool) : Pair (seed c) 0 true c := by
  cases c
  · exact (loaded 0 true 0).pair
  exact (loaded 0 true 1).pair

def total (c : Bool) (w : List Digit) := c.toNat+operand Prod.fst w+operand Prod.snd w
def panel (c : Bool) (w : List Digit) := meter (seed c) w

theorem report (c : Bool) (w : List Digit) :
    rings (panel c w) ↔ 2^w.length ≤ total c w := alarm (prepared c) w

theorem fixed (c d : Bool) (u w : List Digit) (e : u.length=w.length) (j : Int) (l : j≤0) :
    panel c u j=panel d w j := by
  rw [panel,panel,meter,meter,close,close,e,(reaches (prepared c) u).west j l,
    (reaches (prepared d) w).west j l]

theorem tails (c : Bool) (w : List Digit) :
    Past (panel c w) (-4*↑(cutoff (date w.length))) ∧
    ∀j : Int,offset w+630≤j → panel c w j=stock 0 j := by
  refine ⟨Meet.Filter.exterior _ _,?_⟩
  intro j a
  have e : 0≤offset w := by unfold offset;omega
  have s : size true (if c then 1 else 0) ≤630 := by cases c <;> decide
  rw [panel,meter,close,if_neg (by omega),position,east _ _ _ (by omega),seed,
    Wake.exterior _ _ _ _ (.inr (by omega)),stock,stock]
  congr 1
  unfold offset distance
  omega

theorem latency (u : List Digit) (p : Digit) (w : List Digit) :
    time u+1352≤time (u++p::w) := by
  induction u with
  | nil =>
    rw [List.nil_append,time,time,ticks]
    split <;> omega
  | cons q u ih =>
    rw [List.cons_append,time,time]
    omega

theorem digit (c : Bool) (u : List Digit) (p : Digit) (w : List Digit) :
    let v := u++p::w
    run (panel c v) (time u+1352) (offset v-380-↑(distance u))=sum (carry c u) p := by
  dsimp only
  rw [panel,observe _ _ _ (latency u p w) (by
    simp only [offset,distance,List.length_append,List.length_cons];omega),
    show offset (u++p::w)-380-↑(distance u)-offset (u++p::w)= -380-↑(distance u) by omega]
  exact read (prepared c) u p w

theorem last (c : Bool) (w : List Digit) :
    run (panel c w) (time w) (60*↑(slack w)+75)=carry c w := by
  rw [panel,observe _ _ _ (Nat.le_refl _) (by omega),
    show 60*↑(slack w)+75-offset w= -↑(distance w)+75 by unfold offset;omega]
  exact (finish (prepared c) w).probes.2.1

end Rule30.LampStop.Quint.Wake.Ripple
