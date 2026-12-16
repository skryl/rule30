import Rule30.CanalBallotTrainVeto
import Rule30.CanalBallotGateTag

/-! Compare ordinary inputs and single interventions inside the
same fixed receiver. Time zero for this window is 1677*n ticks
after initialization. The two taps are always sites +50 and +44. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

open Meter.Thirteen
open Screen (Seen)
open Poll (post)
set_option Elab.async false
set_option maxRecDepth 4000

def lead (n : Nat) := 1677*n
def source (n : Nat) (a b : Bool) := Gate.board (post n) a b
def enter (n : Nat) (a b : Bool) := run (source n a b) (lead n)
def body (n : Nat) (a b u v : Bool) := Gate.path (enter n a b) 0 u v

/-- At most one switch is used. They are separate comparison runs. -/
def SingleEdit (u v : Bool) := u=false ∨ v=false

structure Result (y : Nat → Row) (a b : Bool) : Prop where
  eight : Gate.Tag.eighth (y 63) 0=if a then Cycle.pair else Cycle.solo
  nine : Gate.Tag.ninth (y 86) 0=if b then Cycle.solo else Cycle.pair
  send : b=true → Pulse (y 221) 0 ∧ ∀i<221,¬hit (y i) 0
  veto : b=false → ∀i,¬hit (y i) 0

variable {a b u v : Bool} {n i : Nat}

theorem arrives (n : Nat) :
    Pulse (run (source n false true) (lead n+221)) 0 ∧
    ∀i<lead n+221,¬hit (run (source n false true) i) 0 := by
  obtain ⟨h,p⟩ := (Gate.ready (post n) false true).arrive
    (u:=false) (v:=false) (by decide) (13*n)
  rw [Gate.genuine,show post n-41*↑(13*n:Nat)=0 by unfold post;omega,
    show 221+129*(13*n)=lead n+221 by unfold lead;omega] at h p
  exact ⟨p,h.2⟩

theorem windows (l : 0<n) :
    Seen (run (enter n false true) 63) 0 74 126 west100 ∧
    Seen (run (enter n false true) 86) 0 97 113 west123 := by
  rw [enter,←run_add,←run_add,Nat.add_comm (lead n) 63,Nat.add_comm (lead n) 86]
  exact stationary (x:=source n false true) (fun _ _ => rfl) l

theorem before (n : Nat) (l : i<221) : ¬hit (run (enter n false true) i) 0 := by
  rw [enter,←run_add]
  exact (arrives n).2 _ (by omega)

theorem high (l : 0<n) (m : SingleEdit u v) :
    Result (body n false true u v) (true ^^ u) ((true ^^ u) ^^ v) := by
  obtain ⟨e,g⟩ := windows l
  obtain ⟨_,p,q⟩ := earlyRead e
  obtain ⟨_,r,s⟩ := lateRead g
  cases u <;> cases v
  · rw [body,Gate.genuine]
    refine ⟨p,r,fun _ => ⟨?_,fun _ z => before n z⟩,fun h => False.elim ((Ne.symm Bool.false_ne_true) h)⟩
    rw [enter,←run_add]
    exact (arrives n).1
  · refine ⟨?_,?_,fun h => False.elim (Bool.false_ne_true h),?_⟩
    · change Gate.Tag.eighth (Gate.restart (enter n false true) 0 false) 0=_
      rw [Gate.restart,Gate.ordinary];exact p
    · change Gate.Tag.ninth (Gate.resume (enter n false true) 0 false true) 0=_
      rw [Gate.resume,Gate.restart,Gate.ordinary,←run_add];exact s
    intro _ i
    rw [body,Gate.path]
    split
    · exact before n (by omega)
    split
    · rw [Gate.restart,Gate.ordinary,←run_add]
      exact before n (by omega)
    rw [Gate.resume,Gate.restart,Gate.ordinary,←run_add]
    exact (vetoNine g).1 0 (i-86)
  · refine ⟨q,?_,fun h => False.elim (Bool.false_ne_true h),?_⟩
    · change Gate.Tag.ninth (Gate.resume (enter n false true) 0 true false) 0=_
      rw [Gate.resume,Gate.ordinary]
      exact (rewrite e).2
    intro _ i
    rw [body,Gate.path]
    split
    · exact before n (by omega)
    split
    · exact (vetoEight e).1 0 (i-63)
    rw [Gate.resume,Gate.ordinary,←run_add]
    exact (vetoEight e).1 0 (23+(i-86))
  · exact False.elim (m.elim (Ne.symm Bool.false_ne_true) (Ne.symm Bool.false_ne_true))

theorem natural (e : (!a && b)=false) (n i : Nat) :
    Lower (run (source n a b) i) (post n) (11+i) := by
  induction i with
  | zero =>
    intro j
    rw [source,run,Gate.board,if_neg (by omega),if_neg (by omega),Poll.seaLower]
  | succ i ih =>
    have q := Gate.quiet (post n) (a:=a) (b:=b) (u:=false) (v:=false)
      (by simp [Gate.result,e]) 0 i
    rw [Gate.genuine,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at q
    exact ih.next q

theorem emptyField (l : 0<n) (e : (!a && b)=false) :
    Gate.Input (enter n a b) 0 false false := by
  intro j g
  have z := (natural e n (lead n)).phase (u:=11) (by unfold lead;omega)
  obtain ⟨k,rfl⟩ : ∃k : Nat,j=post n-↑k := ⟨(post n-j).toNat,by unfold post;omega⟩
  rw [enter,Gate.bare,←Poll.align n,z,Poll.seaLower]

theorem lowBranch (l : 0<n) (e : (!a && b)=false) (m : SingleEdit u v) :
    Result (body n a b u v) (false ^^ u) ((false ^^ u) ^^ v) := by
  have g := emptyField l e
  have h := Gate.Tag.readEight (n:=0) g u v
  have r := Gate.Tag.readNine (n:=0) g u v
  rw [show post 0=0 by decide] at h r
  constructor
  · change Gate.Tag.read 0 (body n a b u v) 8=_
    rw [body,h];cases u <;> rfl
  · change Gate.Tag.read 0 (body n a b u v) 9=_
    rw [body,r];cases u <;> cases v <;> rfl
  · intro q
    obtain ⟨d,p⟩ := g.arrive (u:=u) (v:=v) q 0
    exact ⟨p,d.2⟩
  intro z i
  have w : u=false ∧ v=false := by
    revert z m
    unfold SingleEdit
    cases u <;> cases v <;> decide
  rw [w.1,w.2,body,Gate.genuine,enter,←run_add]
  have x := Gate.quiet (post n) (a:=a) (b:=b) (u:=false) (v:=false)
    (by simp [Gate.result,e]) (13*n) (lead n+i)
  rw [Gate.genuine,show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at x
  exact x

theorem window (l : 0<n) (a b : Bool) (m : SingleEdit u v) :
    Result (body n a b u v) ((!a && b) ^^ u) (Gate.result a b u v) := by
  rw [Gate.result]
  cases e : !a && b with
  | false => exact lowBranch l e m
  | true =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
    rw [e.1,e.2];exact high l m

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
