import Rule30.DoubleRelayBobbinTrackPostBeamFlight

/-! Listen during a public zero window. A rightmost difference on
any admitted moving ray necessarily creates an early high in one
of two adjacent columns. The unperturbed trace is silent. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open Latch.Duo.East.Blank (Holds seen quiet zeros)
set_option Elab.async false

def wait (q d : Nat) := d+2*q-1

def heard (x : Row) (t q d k : Nat) :=
  seen x (date q d k false-t) (post q d k false) (wait q d)

variable {x y : Row} {s q t : Nat}

/-- Entire horizontal gap forced by the two quiet columns. -/
theorem gap (g : Center.Edge x 0) (r : Holds x 0 q) (pos : 0<q) (d k : Nat) :
    Latch.Duo.East.Blank.zeros x (date q d k false)
      (post q d k false-↑(wait q d)-1) (post q d k false+↑(wait q d)) := by
  intro a l u
  unfold post anchor wait at l u
  rw [←Nat.add_zero (date q d k false),scene r (l:=by unfold width;omega)]
  apply (g.after _).2
  unfold date at u
  simp only [base,Bool.toNat_false,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at u ⊢
  omega

theorem quiet_base (g : Center.Edge x 0) (r : Holds x 0 q) (pos : 0<q) (d k : Nat) :
    ¬ heard x 0 q d k := by
  rw [heard,Nat.sub_zero,quiet]
  exact gap g r pos d k

/-- The disturbance may be made at any time up to and including
the appointment. No restriction is placed on its western side. -/
theorem activate (g : Center.Edge x 0) (r : Holds x 0 q)
    (pos : 0<q) (a : 3≤s) (z : s≤4*q+2*d+2)
    (k : Nat) (l : t≤date q d k false)
    (e : Rightmost y (run x t) (↑t-↑s)) : heard y t q d k := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,v⟩ : post q d k false-↑(wait q d)-1≤↑(date q d k false)-↑s ∧
      ↑(date q d k false)-↑s≤post q d k false+↑(wait q d) := by
    unfold wait post anchor;omega
  have bad := (e.after (date q d k false-t)).1
  rw [←run_add,Nat.add_sub_of_le l,
    show (↑t:Int)-↑s+↑(date q d k false-t:Nat)=↑(date q d k false)-↑s by omega,
    gap g r (by omega) d k _ u v] at bad
  exact bad (quiet.mp h _ u v)

/-- Invert exactly one bit in a run, retaining all other bits. -/
def edit (x : Row) (t s : Nat) := Quiet.Beam.veto x t (↑t-↑s)

theorem other (x : Row) (t s : Nat) (j : Int) (l : j≠↑t-↑s) :
    edit x t s j=run x t j := if_neg l

theorem flip (x : Row) (t s : Nat) :
    Rightmost (edit x t s) (run x t) (↑t-↑s) :=
  ⟨by simp [edit,Quiet.Beam.veto],fun _ l => other x t s _ (Int.ne_of_gt l)⟩

theorem prior (x : Row) (t s m : Nat) {a : Int} (l : ↑(t+m:Nat)-↑s<a) :
    run (edit x t s) m a=run x (t+m) a := by
  rw [run_add]
  exact ((flip x t s).after m).2 _ (by omega)

/-- At time zero the edit creates a new leftmost high. Its exact
distance can be read from the first high at the right column alone. -/
theorem seed (g : Center.Edge x 0) (r : Holds x 0 q)
    (a : 0<s) (z : s≤2*q) (d k : Nat) :
    let y := edit x 0 s
    let u := d+2*q-s
    (∀j,j<u → run y (date q d k false+j) (post q d k false)=false) ∧
    run y (date q d k false+u) (post q d k false)=true := by
  have e : Center.Edge (edit x 0 s) (-↑s) := by
    constructor
    · simp [edit,Quiet.Beam.veto,run,g.2 _ (show -(↑s:Int)<0 by omega)]
    intro j l
    exact (other x 0 s j (by omega)).trans (g.2 _ (by omega))
  have h : ∀i≥(0:Int), edit x 0 s i=x i :=
    fun i l => other x 0 s i (by omega)
  have p : Holds (edit x 0 s) 0 q := fun i l =>
    (Ruler.same h _ _ l).trans ((r _ l).trans (h _ l).symm)
  simpa [travel] using first e p d k (b:=false) (by simpa)

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
