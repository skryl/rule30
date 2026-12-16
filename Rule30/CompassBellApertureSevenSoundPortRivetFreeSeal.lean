import Rule30.CompassBellApertureSevenSoundPortRivetFreePacked

/-! Finite certificates of a late trigger or entry into permanent
silence. Neither certificate participates in the preparation or
the every-tick observation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def safeUntil (z : Nat) : Nat → Bool
  | 0 => true
  | j+1 => safeUntil z j && !pair (drive (iter z j) 20)

def Triggers (z j : Nat) :=
  safeUntil z j=true ∧ pair (drive (iter z j) 20)=true

def Seals (z j : Nat) :=
  safeUntil z j=true ∧ iter z j%2^11 ∈ safe 0

instance (z j : Nat) : Decidable (Triggers z j) := by unfold Triggers;infer_instance
instance (z j : Nat) : Decidable (Seals z j) := by unfold Seals;infer_instance

variable {x : Row} {z j : Nat}

theorem unlocked (h : Entry x) (r : East x z) (a : safeUntil z j=true) : Open x j := by
  induction j with
  | zero => intro i l;omega
  | succ j ih =>
    simp only [safeUntil,Bool.and_eq_true,Bool.not_eq_true'] at a
    have v := ih a.1
    intro i l
    by_cases e : i=j
    · subst i
      rw [r.launch h v,a.2]
    exact v i (by omega)

theorem result (h : Entry x) (r : East x z) (a : Triggers z j) :
    First x j ∧ Loss x (date j) := by
  have v := unlocked h r a.1
  have m : First x j := ⟨v,(r.launch h v).trans a.2⟩
  exact ⟨m,failed h m⟩

theorem stable (h : Stage x Loop.high) (j : Nat) : launch x j=false := by
  have d : Stage (run x (26*j)) Loop.high := stageAt h (Loop.living j)
  obtain ⟨_,z,hz,a⟩ := tested d (show 20≤24 by decide)
  have tab : ∀z∈levels true 20,pair z=false := by decide +kernel
  have m : ask (run (run x (26*j)) 20)=pair z :=
    congr (congrArg check (a 0 (by decide)).symm) (a 2 (by decide)).symm
  rw [launch,input,run_add,m]
  exact tab z hz

theorem locked (h : Entry x) (r : East x z) (a : Seals z j) :
    (∀i,launch x i=false) ∧ (∀t, Healthy (run x t) t) ∧ ¬heard x := by
  have v := unlocked h r a.1
  have e := r.stages h v
  have m : Stage (run x (26*j)) Loop.high := by
    refine ⟨(renew h v).1,_,a.2,?_⟩
    intro i l
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,e]
  have g (i : Nat) : launch x i=false := by
    by_cases u : i<j
    · exact v i u
    have p := stable m (i-j)
    rw [launch,input,←run_add,show 26*j+(26*(i-j)+20)=26*i+20 by omega] at p
    exact p
  exact ⟨g,quiet h g,fun ⟨t,d⟩=>Bool.false_ne_true ((quiet h g t).signal.2.symm.trans d)⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
