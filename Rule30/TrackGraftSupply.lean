import Rule30.TrackGraftAlarm

/-! The western register is present from the start. The bit that
reaches it comes from the queue. The preload itself depends only
on the number of turns and is identical in both comparisons. -/
namespace Rule30.TrackGraft
open TrackBrake (clock stop release undo West)
set_option Elab.async false

def schedule (n : Nat) := scene false (83-↑n)
def leadTime (d : Nat) := release (d+1)
def endTime (d : Nat) := stop (d+1)
def frontRow (T : Nat) (b : Bool) (j : Int) :=
  if j<0 then TrackBrake.prior schedule T (-1-j).toNat else TrackBrake.digit b.toNat j

theorem spacing (d : Nat) : endTime d=leadTime d+84 := by
  unfold endTime leadTime stop release clock;omega

theorem undo_common (v w : West) (k : Nat) (h : ∀i<k,v i=w i) :
    ∀i<k+2,undo v i=undo w i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    intro l
    match n with
    | 0 | 1 => rfl
    | n+2 => rw [undo,undo,h n (by omega),ih n (by omega) (by omega),
        ih (n+1) (by omega) (by omega)]

theorem preparation (t n : Nat) (l : n<2*t+184) :
    TrackBrake.prior schedule t n=TrackBrake.prior TrackBrake.command t n := by
  induction t generalizing n with
  | zero =>
    rw [TrackBrake.prior,TrackBrake.prior,schedule,scene,if_neg (by omega),if_pos (by omega),TrackBrake.command]
    by_cases a : n=15
    · subst n;rfl
    rw [decide_eq_false (by omega),decide_eq_false a]
  | succ t ih => exact undo_common _ _ _ ih n (by omega)

theorem waiting (t n : Nat) (l : n<2*t+15) : TrackBrake.prior schedule t n=false := by
  induction t generalizing n with
  | zero =>
    rw [TrackBrake.prior,schedule,scene,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]
  | succ t ih => exact TrackBrake.undo_blank ih n (by omega)

theorem prior_compose (w : West) (m n : Nat) : TrackBrake.prior w (m+n)=TrackBrake.prior (TrackBrake.prior w m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,TrackBrake.prior,TrackBrake.prior,ih]

theorem front_west (b : Bool) (T t : Nat) (l : t≤T) :
    TrackBrake.west (TrackBrake.view (frontRow T b) t)=TrackBrake.prior schedule (T-t) := by
  apply TrackBrake.prior_exact
  funext n
  rw [TrackBrake.west,frontRow,if_pos (by omega),show (-1-(-1-(n:Int))).toNat=n by omega,
    ←prior_compose,Nat.sub_add_cancel l]

theorem front_east (b : Bool) (T : Nat) (j : Int) (h : -2*T≤j) :
    frontRow T b j=TrackBrake.digit b.toNat j := by
  rw [frontRow]
  split
  · rw [waiting _ _ (by omega),TrackBrake.digit,if_neg (by omega)]
  rfl

end Rule30.TrackGraft
