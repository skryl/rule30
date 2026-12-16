import Rule30.DoubleRelayBobbinTrackPostBellOrder

/-! A certificate for one global round. The gate and both of its
individually editable inputs have a prediction at each fixed test
date. Agreement through that round's horizon preserves it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Resume (Record)
set_option Elab.async false

def west (n : Nat) := -884-(stop n:Int)

structure Report (d : Record) (x : Row) (n : Nat) (u b : Bool) : Prop where
  launch : run x d.date d.site=b
  permit : run x d.date (d.site-2)=u
  phase : d.landing%85180=482
  early : d.landing≤bound (rank n)
  received : run x d.receipt 164=(u && b)
  heads : ∀m≤n,run x (probe n m) 15=(u && b)
  edited : ∀m≤n,run (d.edit x d.site) (probe n m-d.date) 15=(u && !b)
  disabled : ∀m≤n,run (d.edit x (d.site-2)) (probe n m-d.date) 15=(!u && b)

variable {n : Nat} {d : Record} {x y : Row} {u b : Bool}

theorem after (n m : Nat) :
    bound (rank n)<probe n m := by
  unfold probe;omega

theorem time (l : d.landing≤bound (rank n)) (p : d.landing%85180=482) (m : Nat) :
    ∃j,probe n m=d.landing+85180*j := by
  have g := after n m
  refine ⟨(probe n m-d.landing)/85180,?_⟩
  unfold probe;omega

theorem transfer (a : ∀j≥west n,x j=y j) (t : Nat) (i : Int) (l : west n+↑t≤i) :
    run x t i=run y t i :=
  light_cone (fun _ r _ => a _ (by omega))

theorem transferEdit (a : ∀j≥west n,x j=y j) (q : Int) (t : Nat) (i : Int)
    (l : west n+↑d.date+↑t≤i) : run (d.edit x q) t i=run (d.edit y q) t i := by
  apply light_cone
  intro j r _
  rw [Record.edit,Record.edit,Quiet.Beam.veto,Quiet.Beam.veto,transfer a _ _ (by omega)]

theorem Report.survives (g : Report d x n u b) (a : ∀j≥west n,x j=y j) : Report d y n u b := by
  have r := Nat.lt_trans (Nat.lt_of_le_of_lt g.early (after n n)) (Nat.lt_succ_self _)
  have p : d.date≤stop n ∧ d.receipt≤stop n := by
    rw [stop]
    unfold Record.landing Record.receipt at r
    unfold Record.receipt;omega
  have s : 164≤d.site := by unfold Record.site Post.here;omega
  refine ⟨(transfer a _ _ (by unfold west;omega)).symm.trans g.launch,
    (transfer a _ _ (by unfold west;omega)).symm.trans g.permit,g.phase,g.early,
    (transfer a _ _ (by unfold west;omega)).symm.trans g.received,?_,?_,?_⟩
  · intro m l
    have b := limits _ _ l
    exact (transfer a _ _ (by unfold west;omega)).symm.trans (g.heads m l)
  · intro m l
    have b := limits _ _ l
    exact (transferEdit a _ _ _ (by unfold west;omega)).symm.trans (g.edited m l)
  intro m l
  have b := limits _ _ l
  exact (transferEdit a _ _ _ (by unfold west;omega)).symm.trans (g.disabled m l)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
