import Rule30.DoubleRelayBobbinTrackQuietRelay

/-! A matched pair of experiments. The two rows at contact differ
at precisely the arriving input cell. The unchanged western half
transmits the result to the receiver at site 73. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Solo
set_option Elab.async false

variable (t n : Nat) (x : Row)

def partner := Beam.veto x 0 (entry t n)

theorem contrast : Rightmost (run (partner t n x) t) (run x t) (port t n) := by
  have e := (Port.edge x 0 (entry t n)).after t
  rw [entry,Int.sub_add_cancel,run] at e
  exact e

theorem matched : run (install t n (partner t n x)) t=
    Beam.veto (install t n x) t (port t n) := by
  have d := contrast t n x
  funext i
  rw [Beam.veto]
  by_cases a : i<port t n
  · rw [if_neg (by omega),bottom _ _ _ _ a,bottom _ _ _ _ a]
  rw [top _ _ _ _ _ (by unfold entry;omega),top _ _ _ _ _ (by unfold entry;omega)]
  by_cases l : i=port t n
  · rw [if_pos l,l]
    exact (show ∀u v : Bool,u≠v → u= !v by decide) _ _ d.1
  rw [if_neg l,d.2 _ (by omega)]

def edit (s : Nat) := if s<t then run (install t n x) s else
    run (Beam.veto (install t n x) t (port t n)) (s-t)

theorem vetoed : edit t n x t=Beam.veto (install t n x) t (port t n) := by
  simp [edit,run]

theorem before (s : Nat) (l : s<t) :
    run (install t n x) s 73=Welcome.field s 73 := by
  rw [Welcome.field,show 25*↑s=(0:Int)+25*↑s by omega,←Quick.Seven.Library.Steer.run_wall]
  have d := (Welcome.far (t+1) n).2.1
  exact light_cone (fun i _ _ => lower t n x i (by omega))

theorem column :
    (fun s => edit t n x s 73)=Welcome.line (install t n (partner t n x)) := by
  funext s
  rw [edit]
  split
  next l => exact (before _ _ _ _ l).trans (before _ _ _ _ l).symm
  next l =>
    rw [←matched,←run_add,Nat.add_sub_of_le (by omega)]
    rfl

theorem toggles (h : run x t (port t n+1)=false) :
    (∃s,Welcome.five (fun u => edit t n x u 73) s) ↔ ¬Welcome.seen (install t n x) := by
  have e := contrast t n x
  have g := (active t n (partner t n x)
    ((e.2 _ (by omega)).trans h)).1
  rw [column]
  change Welcome.seen _ ↔ _
  rw [g,(active t n x h).1]
  exact (show ∀u v : Bool,u≠v → (u=true ↔ ¬v=true) by decide) _ _ e.1

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
