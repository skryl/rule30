import Rule30.WatchHeadCanalWelcomeResult

/-! A preparation using only strict past input pairs. At appointment
time T, neither the chosen cell nor any other site of that row is
used to specify the western plate. The source supplies the upper part
of the initial row unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Solo
set_option Elab.async false

def inverse (z : Row) (j : Int) (b : Bool × Bool) : Nat → Bool × Bool
  | 0 => b
  | m+1 =>
    let p := inverse z j b m
    (localRule (z (j-↑m)) p.1 p.2,p.1)

theorem inverse_recovers (x z : Row) (j : Int) (g : ∀i≤j,z i=Rule30.step x i) (m : Nat) :
    inverse z j (x j,x (j+1)) m=(x (j-↑m),x (j-↑m+1)) := by
  induction m with
  | zero => simp [inverse]
  | succ m ih =>
    rw [inverse,ih,g _ (by omega),Rule30.step,show j-↑(m+1:Nat)=j-↑m-1 by omega,
      Int.sub_add_cancel]
    simp [localRule]

def west : (t : Nat) → (Fin t → Bool × Bool) → Int → Row → Row
  | 0, _, _, z => z
  | t+1, f, j, z => west t (fun i => f i.castSucc) (j-1)
      (fun i => (inverse z j (f ⟨t,by omega⟩) (j-i).toNat).1)

theorem solve (t : Nat) (f : Fin t → Bool × Bool) (j : Int) (x z : Row)
    (a : ∀i≤j,z i=run x t i)
    (b : ∀s : Fin t,let q := j+1-↑t+↑s.val
      f s=(run x s.val q,run x s.val (q+1)))
    (i : Int) (h : i≤j-↑t) : west t f j z i=x i := by
  induction t generalizing j z with
  | zero =>
    rw [west]
    exact a i (by omega)
  | succ t ih =>
    rw [west]
    apply ih
    · intro p hp
      have q := b ⟨t,by omega⟩
      dsimp only at q
      rw [show j+1-↑(t+1:Nat)+↑t=j by omega] at q
      rw [q,inverse_recovers (run x t) z j a,show j-↑(j-p).toNat=p by omega]
    · intro s
      have q := b s.castSucc
      dsimp only [Fin.coe_castSucc] at q ⊢
      rwa [show j-1+1-↑t=j+1-↑(t+1:Nat) by omega]
    omega

def pins (t n : Nat) (x : Row) (s : Fin t) :=
  let q := Gate.entry t n+↑s.val
  (run x s.val q,run x s.val (q+1))

def plate (t n : Nat) (f : Fin t → Bool × Bool) :=
  west t f (Gate.port t n-1) (Gate.dock t n (fun _ => false))

def install (t n : Nat) (x : Row) : Row :=
  fun i => if i<Gate.entry t n then plate t n (pins t n x) i else x i

theorem blind (t n : Nat) (x : Row) : install t n x=Gate.stage t n x := by
  funext i
  rw [install]
  split
  next l =>
    apply solve
    · intro p hp
      rw [Gate.restore,Gate.dock,Gate.dock,if_pos (show p<Gate.port t n by omega),
        if_pos (show p<Gate.port t n by omega)]
    · intro s
      simp only [pins,Int.sub_add_cancel]
      rw [Gate.rays _ _ _ _ _ (by unfold Gate.entry;omega),
        Gate.rays _ _ _ _ _ (by unfold Gate.entry;omega)]
      rfl
    unfold Gate.entry at l
    omega
  next l => exact (Gate.upper _ _ _ _ (by omega)).symm

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock
