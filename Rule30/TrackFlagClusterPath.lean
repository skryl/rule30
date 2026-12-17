import Rule30.TrackFlagClusterClock

/-! Retiming inserts longer coasts on the same moving rays.
Every real change of ray still consists of a one-tick pause.
The absolute sensor speed at every tick is zero or one. -/
namespace Rule30.TrackPairRead.Cluster
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (edge)
open TrackFlag.Walk.Feed (date)
open Solo (amount depth finish)
set_option Elab.async false
set_option maxHeartbeats 2000000

def level (p : CTS.Program) (m t : Nat) :=
  let e := clock (P p) m t
  amount p e (t-origin (P p) m e)

def path (p : CTS.Program) (m t : Nat) : Int := ↑t-2-↑(level p m t)

variable {p : CTS.Program} {e m t : Nat}

theorem gradual (p : CTS.Program) (e t : Nat) :
    amount p e (t+1)=amount p e t ∨ amount p e (t+1)=amount p e t+1 := by
  by_cases y : date p e≤t+8
  · by_cases z : t+1≤finish p e+30
    · have h := Solo.speed p t
      rw [Solo.path,Solo.path,Solo.level,Solo.level,Solo.during y (by omega),
        Solo.during (e:=e) (by omega) z] at h
      omega
    left
    rw [Solo.late (e:=e) (t:=t+1) (by omega),Solo.late (by omega)]
  left
  rw [Solo.early (e:=e) (t:=t+1) (by omega),Solo.early (by omega)]

theorem change (p : CTS.Program) (m t : Nat) :
    level p m (t+1)=level p m t ∨ level p m (t+1)=level p m t+1 := by
  let e := clock (P p) m t
  dsimp only [level]
  rcases tick (pos p) m t with d|⟨d,h⟩
  · rw [d]
    by_cases l : origin (P p) m e≤t
    · rw [show t+1-origin (P p) m (clock (P p) m t)=t-origin (P p) m e+1 by
        change t+1-origin (P p) m e=_;omega]
      exact gradual _ _ _
    have k : t+1-origin (P p) m (clock (P p) m t)=t-origin (P p) m (clock (P p) m t) := by
      change t+1-origin (P p) m e=t-origin (P p) m e;omega
    exact .inl (congrArg _ k)
  left
  rw [d]
  have s := step (pos p) m (show 0<e from positive _ _ _)
  have k := enough p e
  have a := Solo.room p e
  have b := Solo.room p (e+1)
  change t+1=origin (P p) m (e+1) at h
  change amount p (e+1) (t+1-origin (P p) m (e+1))=amount p e (t-origin (P p) m e)
  rw [Solo.early (e:=e+1) (by omega),Solo.late (by omega)]

theorem speed (p : CTS.Program) (m t : Nat) :
    path p m (t+1)=path p m t ∨ path p m (t+1)=path p m t+1 := by
  have g := change p m t
  unfold path
  omega

theorem neverReturns (p : CTS.Program) (m t u : Nat) (h : t≤u) :
    path p m u-↑u≤path p m t-↑t := by
  induction h with
  | refl => omega
  | @step u h ih =>
    have := speed p m u
    change path p m (u+1)-↑(u+1:Nat)≤_
    omega

theorem leaves (h : origin (P p) m e≤t) : path p m t-↑t≤Solo.ray e := by
  have a : e≤clock (P p) m t := by
    by_cases g : clock (P p) m t<e
    · have b := monotone (pos p) m (Nat.succ_pos _) g
      have k := ends (pos p) m t
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans b h) k)
    omega
  dsimp only [path,level,amount,Solo.ray,depth,Solo.span]
  omega

end Rule30.TrackPairRead.Cluster
