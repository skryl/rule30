import Rule30.WatchHeadCanalSoloArmedRoute

/-! One stationary cell suffices. Alignment to the 19-cell
packet displacement is unnecessary. A westbound departure must
cross the column before reaching the other side. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def beatAt (j : Int) (t : Nat) := Steer.wall (j+25*↑t)
def Quiet (x : Row) (j : Int) := ∀t,run x t 0=beatAt j t 0
def Alarm (x : Row) := ∃t,run x (t+137) 0≠run x t 0

variable {x : Row} {i j : Int}

theorem Western (g : ∀i<0,x i=Steer.wall j i) (q : Quiet x j) (t : Nat) :
    ∀i≤0,run x t i=beatAt j t i := by
  induction t with
  | zero =>
    intro i l
    by_cases h : i=0
    · rw [h];exact q 0
    rw [run,beatAt,Int.natCast_zero];simp only [Int.mul_zero,Int.add_zero]
    exact g i (by omega)
  | succ t ih =>
    intro i l
    by_cases h : i=0
    · rw [h];exact q _
    have z : beatAt j (t+1)=Rule30.step (beatAt j t) := by
      rw [beatAt,beatAt,Steer.step_wall,show j+25*↑(t+1:Nat)=j+25*↑t+25 by omega]
    rw [run,z,Rule30.step,Rule30.step,ih _ (by omega),ih i l,ih _ (by omega)]

theorem crossing (h : Present x j false) (l : 0≤j) : ¬Quiet x j := by
  intro q
  let k := j.toNat+1
  have a : Present (run x (65*k)) (j+(-19)*↑k) false := h.repeat k
  have f := Western (fun i p => h.below i (by omega)) q (65*k)
    (j+(-19)*↑k) (by unfold k;omega)
  apply a.first.2
  rw [f]
  unfold beatAt Steer.wall Steer.base
  congr 2;omega

theorem Quiet.later (h : Quiet x j) {d : Nat} (p : (i-j-25*↑d)%137=0) :
    Quiet (run x d) i := by
  intro t
  rw [←run_add,h]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem Launch.disrupt (h : Launch x j) (l : 13≤j) : ¬Quiet x j := by
  intro q
  rcases h.send with g|g
  · exact crossing g (by omega) (q.later (by omega))
  exact crossing g (by omega) (q.later (by omega))

theorem quiet (q : Quiet x j) : ¬Alarm x := by
  rintro ⟨t,e⟩
  apply e
  rw [q,q]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem unbroken (w : ∀i<j,x i=Steer.wall j i) (l : 137≤j) (h : ¬Alarm x) :
    Quiet x j := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases r : t<137
    · rw [beatAt,←Steer.run_wall]
      exact light_cone (fun i _ _ => w _ (by omega))
    have z : run x (t-137+137) 0=run x (t-137) 0 :=
      Classical.byContradiction (fun e => h ⟨_,e⟩)
    rw [show t-137+137=t by omega] at z
    rw [z,ih (t-137) (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
