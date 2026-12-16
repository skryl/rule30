import Rule30.DoubleRelayBobbinTrackQuietVeto

/-! Optional external veto. Reserve one extra ray on the west
of the unchanged input and give its final cell a fixed high. The
plate uses only earlier pin values and never examines the selected
input at the appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Solo
set_option Elab.async false

def block (t n : Nat) (x : Row) : Row := fun i =>
  if i≤Gate.entry t n then
    west t (fun s =>
        let q := Gate.entry t n+1+↑s.val
        (run x s.val q,run x s.val (q+1)))
      (Gate.port t n) (Gate.dock t n (fun _ => true)) i
  else x i

private theorem witness (t n : Nat) (x : Row) :
    ∃y : Row,(∀i>Gate.entry t n,y i=x i) ∧ run y t (Gate.port t n)=true := by
  cases e : run x t (Gate.port t n)
  · refine ⟨Beam.veto x 0 (Gate.entry t n),(Port.edge x 0 _).2,?_⟩
    have h := ((Port.edge x 0 (Gate.entry t n)).after t).1
    rw [run,Gate.entry,Int.sub_add_cancel,e] at h
    exact (show ∀b : Bool,b≠false → b=true by decide) _ h
  exact ⟨x,fun _ _ => rfl,e⟩

private theorem fake (t n : Nat) (x : Row) :
    ∃y : Row,block t n x=Gate.stage t n y ∧ run y t (Gate.port t n)=true := by
  obtain ⟨y,u,e⟩ := witness t n x
  refine ⟨y,?_,e⟩
  funext i
  rw [block]
  split
  next l =>
    apply solve
    · intro p hp
      rw [Gate.restore]
      by_cases h : p<Gate.port t n
      · rw [Gate.dock,Gate.dock,if_pos h,if_pos h]
      rw [Gate.fixed _ _ _ _ (by omega),Gate.fixed _ _ _ _ (by omega),
        show p=Gate.port t n by omega,e]
    · intro s
      have f (j : Int) (l : Gate.entry t n+↑s.val<j) :
          run (Gate.stage t n y) s.val j=run x s.val j := by
        rw [Gate.rays _ _ _ _ _ (by omega)]
        exact light_cone (fun i g _ => u _ (by omega))
      dsimp only
      rw [f _ (by unfold Gate.entry;omega),f _ (by unfold Gate.entry;omega),
        show Gate.port t n+1-↑t=Gate.entry t n+1 by unfold Gate.entry;omega]
    exact l
  next l => rw [Gate.upper _ _ _ _ (by omega),u _ (by omega)]

theorem stopped (t n : Nat) (x : Row) :
    Welcome.quiet (block t n x) ∧
    (∀i<Gate.bound t n,block t n x i=Quick.Seven.Library.Steer.wall 0 i) := by
  obtain ⟨y,d,e⟩ := fake t n x
  rw [d]
  exact ⟨Welcome.control t n y e,Gate.lower _ _ _⟩

theorem higher (t n : Nat) (x : Row) (s : Nat) (i : Int) (g : Gate.entry t n+↑s<i) :
    run (block t n x) s i=run x s i := by
  apply light_cone
  intro j h _
  rw [block,if_neg (by omega)]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock
