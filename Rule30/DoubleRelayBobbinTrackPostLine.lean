import Rule30.DoubleRelayBobbinTrackPost
import Rule30.TrackChimeCourierAlarm

/-! Every selected raw head travels indefinitely, or passes its
original value to a finite itinerary and recurring detector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post
open TrackChime.Courier
open TagRelay.Apex hiding period
open HiddenTile.Fir (view)
set_option Elab.async false

variable (x : Row) (t k : Nat)

theorem copies {z : Row} {b : Bool} {n : Nat} (g : Port (source z k) (control n) b)
    (l : Nat) :
    Port (view (run z (period n*l)) (160+↑k-↑l)) (control n) b ∧
    run z (period n*l) (here k-↑l)=b := by
  have h := travel g l
  have p : trip n (source z k) l=view (run z (period n*l)) (160+↑k-↑l) := by
    funext j
    rw [trip,source,HiddenTile.Fir.view_run,view,view,view]
    congr 1
    omega
  rw [p] at h
  have q := (window h).2.2.2.2
  rw [view,show (160:Int)+↑k-↑l+4=here k-↑l by unfold here;omega] at q
  exact ⟨h,q⟩

theorem line (n l : Nat) :
    let y := mount x t k (control n)
    let b := run x t (here k)
    Port (view (run y (t+period n*l)) (160+↑k-↑l)) (control n) b ∧
    run y (t+period n*l) (here k-↑l)=b ∧
    run (Quiet.Beam.veto y t (here k)) (period n*l) (here k-↑l)= !b := by
  dsimp only
  rw [run_add]
  have a := copies k (launched x t k (control n)) l
  exact ⟨a.1,a.2,(copies k (toggle x t k (control n)) l).2⟩

theorem sink : Sink.Launch (run (mount x t k (prepare 391 k Sink.west)) t) k
    (run x t (here k)) := launched ..

theorem alter : Sink.Launch (Quiet.Beam.veto (mount x t k (prepare 391 k Sink.west)) t (here k)) k
    (!run x t (here k)) := toggle ..

theorem onward :
    let y := mount x t k (prepare 391 k Sink.west)
    let b := run x t (here k)
    run y (t+73400320*k) 164=b ∧
    run (Quiet.Beam.veto y t (here k)) (73400320*k) 164= !b := by
  intro y b
  have a := (window (restored (x:=y) (t:=t) (k:=k) (y:=Sink.west) (sink x t k))).2.2.2.2
  have p := (window (restored (x:=Quiet.Beam.veto y t (here k)) (t:=0)
    (k:=k) (y:=Sink.west) (alter x t k))).2.2.2.2
  rw [Nat.zero_add] at p
  exact ⟨a,p⟩

def repeats (alarm : Row → Nat → Prop) (x : Row) := ∀cut,∃u,cut≤u ∧ alarm x u

theorem later {z : Row} {alarm : Row → Nat → Prop} (a : Nat)
    (e : ∀s,alarm z (a+s) ↔ alarm (run z a) s) :
    repeats alarm z ↔ repeats alarm (run z a) := by
  constructor
  · intro h c
    obtain ⟨t,l,f⟩ := h (a+c)
    exact ⟨t-a,by omega,(e _).mp (by rwa [Nat.add_sub_of_le (by omega)])⟩
  intro h c
  obtain ⟨t,l,f⟩ := h c
  exact ⟨a+t,by omega,(e _).mpr f⟩

theorem shift (s : Nat) : Sink.alarm x (t+s) ↔ Sink.alarm (run x t) s := by
  rw [Sink.alarm,Sink.alarm,Sink.guard,Sink.guard]
  simp only [Nat.add_assoc]
  rw [Beacon.shift]
  simp only [run_add x t]

theorem verdict :
    let y := mount x t k (prepare 391 k Sink.west)
    let b := run x t (here k)
    (repeats Sink.alarm y ↔ b=true) ∧
    ((∃s,Sink.alarm y (t+s)) ↔ b=true) ∧
    (repeats Sink.alarm (Quiet.Beam.veto y t (here k)) ↔ b=false) := by
  intro y b
  rw [later t (shift y t)]
  refine ⟨Sink.forever (sink x t k),?_,(Sink.forever (alter x t k)).trans (iff_of_eq (Bool.not_eq_true' _))⟩
  simp only [shift]
  exact Sink.exact (sink x t k)

end Rule30.DoubleRelay.Bobbin.Track.Post
