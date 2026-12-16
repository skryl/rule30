import Rule30.TideRegisterView

/-! The first delivered request is sufficient and necessary.
After it the wire may keep sending, idle or erase each lap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
open Rule30.TideKernel.Watch.RepeatPort (symbol)
open DoubleRelay.Bobbin.Track
variable {z : Row}
variable {s : Wire} {m : Movie}
open Rule30.TideKernel.Watch (goal lowerEq)
open Rule30.TideKernel.Watch.RepeatPort (idle fired later)

def Pending (s : Wire) (t : Nat) := ∀u,u≤t → inputAt s u≠some true

theorem Link.steady (h : Link s m) (l : 374≤t) (z : Pending s t) :
    wide t (bits (m t))=true := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases q : t+1=374
    · rw [q];exact h.initial
    have a : wide (t+1) (advance m t)=true :=
      nextWide (ih (by omega) (fun u d => z u (by omega)))
    cases e : inputAt s (t+1) with
    | none => exact (sameWide (h.absent (by omega) e) _).trans a
    | some b =>
      cases b
      · exact idle a (schedule e).2.1 (h.present (by omega) e)
      exact False.elim (z _ (by omega) e)

theorem Link.quiet (h : Link s m) (z : Pending s t) : output m t=tone t := by
  by_cases l : t≤374
  · rw [output,h.start _ l]
    have a := Watch.live t
    rw [Watch.plain] at a
    exact a
  rw [lowBit]
  exact readWide (h.steady (by omega) z)

theorem Link.launch (h : Link s m) (z : ∀u,u<t → inputAt s u≠some true)
    (e : inputAt s t=some true) :
    Rule30.TideKernel.Watch.RepeatPort.known 0 (bits (m t)) := by
  obtain ⟨l,a,_⟩ := schedule e
  cases t with
  | zero => omega
  | succ t =>
    have q : wide (t+1) (advance m t)=true :=
      nextWide (h.steady (by omega) (fun u f => z u (by omega)))
    exact fired q a (h.present (by omega) e)

theorem Link.progress (h : Link s m) (z : ∀u,u<t → inputAt s u≠some true)
    (e : inputAt s t=some true) (d : n≤101) :
    Rule30.TideKernel.Watch.RepeatPort.known n (bits (m (t+n))) := by
  obtain ⟨l,a,_⟩ := schedule e
  induction n with
  | zero => exact h.launch z e
  | succ n ih =>
    have j : Rule30.TideKernel.Watch.RepeatPort.known (n+1) (advance m (t+n)) :=
      Rule30.TideKernel.Watch.RepeatPort.nextFront (by omega) (ih (by omega)) a
    rw [←Nat.add_assoc]
    cases f : inputAt s (t+n+1) with
    | none =>
      exact Rule30.TideKernel.Watch.RepeatPort.sameFront
        (lowerEq (h.absent (by omega) f).symm (by decide : 35≤36)) d j
    | some b =>
      have k := (schedule f).2.1
      have q := later j (by omega) d (by omega) b
      refine Rule30.TideKernel.Watch.RepeatPort.sameFront ?_ d q
      rw [←h.present (by omega) f,Nat.mod_mod]

theorem Link.receipt (h : Link s m) (z : ∀u,u<t → inputAt s u≠some true)
    (e : inputAt s t=some true) :
    First (output m) (t+101) := by
  obtain ⟨l,a,_⟩ := schedule e
  have q (n : Nat) (d : n≤101) : output m (t+n)=goal n :=
    (lowBit ..).trans (Rule30.TideKernel.Watch.RepeatPort.receipt d (h.progress z e d))
  apply contact (by omega) (by omega)
  · intro u b
    by_cases f : u<t
    · exact h.quiet (fun n g => z n (by omega))
    have w := q (u-t) (by omega)
    rw [show t+(u-t)=u by omega,goal,if_neg (by omega),tone,
      show (11+(u-t))%22=u%22 by omega] at w
    exact w
  exact q 101 (by decide)

theorem Link.first (h : Link s m) (z : ∀k,k<n → s k≠some true)
    (e : s n=some true) : First (output m) (visit n+101) := by
  apply h.receipt _ ((event s n).trans e)
  intro u l f
  obtain ⟨_,_,v,q⟩ := schedule f
  exact z _ (by unfold visit at *;omega) q

theorem least {P : Nat → Prop} (e : ∃n,P n) : ∃n,(∀k,k<n → ¬P k) ∧ P n := by
  obtain ⟨n,q⟩ := e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases f : ∃k,k<n ∧ P k
    · obtain ⟨k,l,h⟩ := f
      exact ih k l h
    exact ⟨n,fun k l w => f ⟨k,l,w⟩,q⟩

theorem Link.detect (h : Link s m) : heard (output m) ↔ ∃n,s n=some true := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro f
    apply silence _ e
    intro t
    apply h.quiet
    intro u _ q
    exact f ⟨_,(schedule q).2.2.2⟩
  intro e
  obtain ⟨n,z,f⟩ := least e
  exact ⟨_,(h.first z f).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
