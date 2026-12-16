import Rule30.DoubleRelayBobbinTrackQuietVeto

/-! An enabled western gate with a live high input. Initialize from
the two strictly earlier moving pins only. At the configured tick a
saturating high immediately west of the input makes the entire lower
half independent of this bit. The input chooses the outgoing waves. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Quiet.Dock (inverse west solve inverse_recovers)
open Solo
set_option Elab.async false

variable (t n : Nat)

def port := Gate.port (t+1) n
def entry := port t n-↑t
def target (i : Int) :=
  (inverse (Gate.dock (t+1) n (fun _ => false)) (port t n-1)
    (true,false) (port t n-1-i).toNat).1

def pins (x : Row) (s : Fin t) :=
  let a := entry t n+↑s.val
  (run x s.val a,run x s.val (a+1))

def install (x : Row) : Row := fun i =>
  if i<entry t n then west t (pins t n x) (port t n-1) (target t n) i else x i

theorem top (x : Row) (s : Nat) (i : Int) (g : entry t n+↑s≤i) :
    run (install t n x) s i=run x s i := by
  apply light_cone
  intro j h _
  rw [install,if_neg (by omega)]

private theorem sat (x : Row) (j : Int) (b : Bool) (m : Nat) :
    (inverse x j (true,false) m).1=(inverse x j (true,b) m).1 := by
  cases m with
  | zero => rfl
  | succ m =>
    have aux : inverse x j (true,false) (m+1)=inverse x j (true,b) (m+1) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Dock.inverse,ih];rfl
    rw [aux]

private theorem guard (x : Row) : ∃y : Row,
    (∀i≥entry t n,y i=x i) ∧ run y t (port t n-1)=true := by
  cases e : run x t (port t n-1)
  · refine ⟨Beam.veto x 0 (entry t n-1),fun i l =>
      (Port.edge x 0 _).2 i (by omega),?_⟩
    have h := ((Port.edge x 0 (entry t n-1)).after t).1
    rw [run,show entry t n-1+↑t=port t n-1 by unfold entry;omega,e] at h
    exact (show ∀b : Bool,b≠false → b=true by decide) _ h
  exact ⟨x,fun _ _ => rfl,e⟩

private theorem placement (x : Row) : ∃y : Row,
    install t n x=Gate.stage (t+1) n y ∧
    ∀i<port t n,run (Gate.stage (t+1) n y) t i=target t n i := by
  obtain ⟨y,a,b⟩ := guard t n x
  let z := Gate.stage (t+1) n y
  have g : run z t (port t n-1)=true := by
    rw [show z=Gate.stage (t+1) n y from rfl,Gate.rays _ _ _ _ _ (by unfold Gate.entry port;omega),b]
  have d (i : Int) (l : i<port t n) : run z t i=target t n i := by
    let j := port t n-1
    let u := Gate.dock (t+1) n (fun _ => false)
    have f (p : Int) (h : p≤j) : u p=Rule30.step (run z t) p := by
      have e : p<Gate.port (t+1) n := by unfold j port at h;omega
      change u p=run (Gate.stage (t+1) n y) (t+1) p
      rw [Gate.restore,show u=Gate.dock (t+1) n (fun _ => false) from rfl,
        Gate.dock,Gate.dock,if_pos e,if_pos e]
    have m := inverse_recovers (run z t) u j f (j-i).toNat
    rw [show j-↑(j-i).toNat=i by unfold j;omega,show run z t j=true from g] at m
    exact ((sat u j (run z t (j+1)) (j-i).toNat).trans (congrArg Prod.fst m)).symm
  refine ⟨y,?_,d⟩
  funext i
  rw [install]
  split
  next hi =>
    apply solve
    · exact fun p l => (d p (by omega)).symm
    · intro s
      have e (p : Int) (h : entry t n+↑s.val≤p) : run z s.val p=run x s.val p := by
        rw [show z=Gate.stage (t+1) n y from rfl,Gate.rays _ _ _ _ _ (by
          unfold Gate.entry
          unfold entry port at h
          omega)]
        exact light_cone (fun j l _ => a _ (by omega))
      simp only [pins,Int.sub_add_cancel,←show entry t n=port t n-↑t from rfl]
      exact Prod.ext (e _ (Int.le_refl _)).symm (e (entry t n+↑s.val+1) (by omega)).symm
    unfold entry at hi
    omega
  next hi =>
    rw [Gate.upper _ _ _ _ (by unfold Gate.entry;unfold entry port at hi;omega),a _ (by omega)]

theorem bottom (x : Row) : ∀i<port t n,run (install t n x) t i=target t n i := by
  obtain ⟨y,e,d⟩ := placement t n x
  rw [e]
  exact d

theorem fixed : target t n (port t n-1)=true := by simp [target,Dock.inverse]

theorem lower (x : Row) : ∀i<Gate.bound (t+1) n,
    install t n x i=Quick.Seven.Library.Steer.wall 0 i := by
  obtain ⟨y,e,_⟩ := placement t n x
  rw [e]
  exact Gate.lower _ _ _

theorem invert (x : Row) (h : run x t (port t n+1)=false) :
    run (install t n x) (t+1) (port t n)= !run x t (port t n) := by
  rw [run,Rule30.step,bottom _ _ _ _ (by omega),fixed,top _ _ _ _ _ (by unfold entry;omega),
    top _ _ _ _ _ (by unfold entry;omega),h]
  simp [localRule]

theorem active (x : Row) (h : run x t (port t n+1)=false) :
    let z := install t n x
    (Welcome.seen z ↔ run x t (port t n)=true) ∧
    (Welcome.seen z → Welcome.Arrival z (Welcome.arrival (t+1) n)) ∧
    (¬Welcome.seen z → Welcome.quiet z) := by
  obtain ⟨y,e,_⟩ := placement t n x
  have g := invert t n x h
  rw [e,port,Gate.rays _ _ _ _ _ (by unfold Gate.entry;omega)] at g
  have d := (Welcome.selected y (t+1) n).2.2
  rw [g,Bool.not_eq_false'] at d
  rw [e]
  exact d

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
