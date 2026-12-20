import Rule30.BobbinRelayRailTwinStageAndWave

/-!
The one-bit result controls every subsequent forward speed choice.
All unedited probes and trial probes use the same linear dates and
moving sites. No inverse scheduling is needed for these observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def ray (k : Nat) := 21+3493*k
def time (k : Nat) := 5+2385*k
def site (k : Nat) : Int := ↑(time k)-↑(ray k)

variable {x : Tape} {n i : Nat} {v : Bool}

theorem advance (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead v))
    (w : Window x n 3493 Turn.after) :
    Primed x (n+3493) pulse (15*(i+Turn.speed v)) (Turn.lead v) := by
  cases v
  · exact Turn.NextLow.active hn h w
  · exact Turn.NextHigh.active hn h w

theorem exactFront (h : Primed x n pulse (15*i) (Turn.lead v)) : Ahead x n i := by
  have e : past pulse (15*i)=train pulse [] i := by
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega];rfl
  refine ⟨h.train.trans e,?_⟩
  cases v <;> exact (future_cons.mp h.mark).1

theorem iterate (p q v : Bool) (k : Nat) :
    let y := steps (test p q v Turn.stock) 4
    Primed y (ray k+1) pulse (15*(Turn.speed v*k)) (Turn.lead v) ∧
    drop y (ray k+1)=Turn.stock := by
  induction k with
  | zero => exact boot p q v Turn.stock
  | succ k ih =>
    obtain ⟨h,d⟩ := ih
    have f : Turn.stock=Rec.concat Turn.after 3493 Turn.stock :=
      (Stage.fixed (l:=3493) Turn.after 1).symm
    obtain ⟨w,e⟩ := Stage.unpack (d.trans f)
    rw [show ray (k+1)+1=ray k+1+3493 by unfold ray;omega,Nat.mul_succ]
    exact ⟨advance (by unfold ray;omega) h w,e⟩

theorem physical (p q : Bool) (k : Nat) :
    Ahead (steps (start p q Turn.stock) 5) (ray k+1) (Turn.speed (p && q)*k) := by
  have h := exactFront (iterate p q (p && q) k).1
  rw [ordinary,←steps_add] at h
  exact h

theorem probe (p q v : Bool) (k : Nat) (l : 0<k) :
    atTime (test p q v Turn.stock) (time k-1) (ray k)=v := by
  have h := exactFront (iterate p q v k).1
  have f := forward_sample (r:=159*k) h (by cases v <;> simp [Turn.speed] <;> omega)
  have e : (159*k != Turn.speed v*k)=v := by
    cases v
    · exact bne_self_eq_false _
    · exact bne_iff_ne.mpr (show 159*k≠160*k by omega)
  rw [e,run_eq,←steps_add,←Nat.mul_assoc,←run_eq] at f
  rw [show time k-1=4+2385*k by unfold time;omega]
  exact f

theorem diagnostic (p q v : Bool) (k : Nat) (l : 0<k) :
    Rule30.run (Rec.trial (row (start p q Turn.stock)) 1 (-1) v)
      (time k-1) (site k)=v := by
  have z := Rec.placed (start p q Turn.stock) 2 1 v (time k) (ray k)
    (by unfold time;omega)
  rw [Rec.edited,run_eq _ 1] at z
  exact z.symm.trans (probe p q v k l)

theorem signal (p q : Bool) (k : Nat) (l : 0<k) :
    Rule30.run (row (start p q Turn.stock)) (time k) (site k)=(p && q) := by
  have z := probe p q (p && q) k l
  rw [ordinary,run_eq,←steps_add,show 1+(time k-1)=time k by unfold time;omega,
    ←run_eq] at z
  simpa only [site,atTime,Cascade.frame,Int.zero_add] using z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
