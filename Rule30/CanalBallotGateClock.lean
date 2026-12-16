import Rule30.CanalBallotGateRoute

/-! A single and unchanged queue receiver. Positive and negative
results apply to both unedited runs and all four combinations of
diagnostic switches. The detector has no time or phase input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate

open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def laps (n : Nat) := 17+129*n

def stopped (y : Nat → Row) (j : Nat) :=
  FirstAt (fun t => hit (y t) 0) (13*j) ∧ (∀ k<j,Lap y k) ∧ Drain y j ∧ Notified y j

def running (y : Nat → Row) :=
  (∀j,Lap y j) ∧ (∀i,Beating y i) ∧ ∀i,¬hit (y i) 0 ∧ ¬Meter.Thirteen.alarm y i ∧ ¬Meter.alarm y i

variable {x : Row} {y : Nat → Row} {a b u v : Bool} {t j n : Nat}

theorem Input.clock (h : Input x (post n) a b)
    (l : ∀ i<t, ¬hit (path x (post n) u v i) 0) :
    Lower (path x (post n) u v t) 0 (11+t) := by
  induction t with
  | zero =>
    change Lower x 0 11
    intro i
    rw [h _ (by unfold post;omega),board,if_neg (by unfold post;omega),
      if_neg (by unfold post;omega),Poll.align,Poll.seaLower]
  | succ t ih =>
    have g := (ih (fun i q => l _ (by omega))).next (l t (by omega))
    intro i
    rw [pathStep _ _ _ _ _ _ (by unfold post;omega),←Nat.add_assoc]
    exact g i

theorem lap (h : ∀ i≤13*j+13,Lower (y i) 0 (11+i))
    (q : ¬hit (y (13*j)) 0) : Lap y j := by
  have r := (h (13*j) (by omega)).phase (u:=11) (by omega)
  exact ⟨singleton r,Bool.eq_false_iff.mpr (fun p => q ⟨r.current,p⟩),
    paired (Meter.pairHigh ((h _ (by omega)).phase (by omega))),
    singleton ((h _ (by omega)).phase (by omega))⟩

theorem Input.release (h : Input x (post n) a b) (e : result a b u v=true) :
    stopped (path x (post n) u v) (laps n) := by
  obtain ⟨p,s⟩ := h.arrive e (13*n)
  rw [show post n-41*↑(13*n:Nat)=0 by unfold post;omega,
    show 221+129*(13*n)=13*laps n by unfold laps;omega] at p s
  have r (i : Nat) (l : i≤13*laps n) :
      Lower (path x (post n) u v i) 0 (11+i) :=
    h.clock (fun k t => p.2 k (by omega))
  refine ⟨p,fun k l => lap (fun i g => r i (by omega)) (p.2 _ (by omega)),?_⟩
  exact Meter.Thirteen.release (fun i g => ⟨r i (by omega) 11,r i (by omega) 26⟩)
    ⟨s.1,s.now.2⟩ (resumeAt _ _ _ _ (by unfold laps;omega))

theorem Input.active (h : Input x (post n) a b)
    (q : ∀ i, ¬hit (path x (post n) u v i) 0) : running (path x (post n) u v) := by
  have r (i : Nat) : Lower (path x (post n) u v i) 0 (11+i) :=
    h.clock (fun k _ => q k)
  refine ⟨fun j => lap (fun i _ => r i) (q _),fun i => ⟨r i 11,r i 26⟩,
    fun i => ⟨q i,dormant (fun k _ => r k 11),Meter.Thirteen.quiet (fun k _ => r k 26)⟩⟩

theorem Input.refuse (h : Input x (post n) a b) (e : result a b u v=false)
    (m : (a || b || u || v)=true) : running (path x (post n) u v) := by
  apply h.active
  intro i
  have r := h.block e m (13*n) i
  rwa [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at r

theorem waiting (n : Nat) (e : result a b u v=false) :
    running (path (board (post n) a b) (post n) u v) := by
  apply (ready (post n) a b).active
  intro i
  have r := Gate.quiet (post n) e (13*n) i
  rwa [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at r

theorem live (n : Nat) (a b : Bool) :
    if !a && b then Released (board (post n) a b) (laps n)
    else Active (board (post n) a b) := by
  have q : result a b false false=(!a && b) := by simp [result]
  split
  · rename_i e
    have r := (ready (post n) a b).release (q.trans e)
    rw [genuine] at r
    exact r
  rename_i e
  have r := waiting n (q.trans (Bool.eq_false_iff.mpr e))
  rw [genuine] at r
  exact r

theorem verdict (n : Nat) (a b u v : Bool) :
    let y := path (board (post n) a b) (post n) u v
    ((∃ t,Meter.Thirteen.alarm y t) ↔ result a b u v=true) ∧
    ((∃ t,Meter.alarm y t) ↔ result a b u v=true) := by
  dsimp only
  cases e : result a b u v with
  | true =>
    have r := ((ready (post n) a b).release e).2.2.2
    exact ⟨iff_of_true ⟨_,r.2.1.1⟩ rfl,iff_of_true ⟨_,r.2.2.2.1⟩ rfl⟩
  | false =>
    have r := (waiting n e).2.2
    exact ⟨iff_of_false (fun ⟨i,h⟩ => (r i).2.1 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (r i).2.2 h) (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate
