import Rule30.WatchHeadCanalAnthemClock

/-! Exact tape and command semantics for every generation,
including generations after the stationary receiver first rings. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Flare.Focus.Path (state)
open Flare.Focus (cfg)
open Compass.Pulse (Word)

def marked (a : Bool) := Halts CTS.next target.marked (CTS.initial program [a])
def shape := [1,2]
def word (k : Nat) := List.replicate (k/2+1) true
def age (k : Nat) := Binary.elapsed program [true] k

theorem position (k : Nat) : (Queue.phase program (3*k)).val=k%2 :=
  congrArg (fun i => i%2) (Nat.mul_div_cancel_left k (by decide : 0<3))

theorem append (k : Nat) :
    production program (3*k) true=List.replicate (1+k%2) true := by
  change (if (Queue.phase program (3*k)).val=0 then [true] else pair)=_
  rw [position]
  rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> rw [e] <;> rfl

theorem exactTape (k : Nat) :
    state program [true] k=cfg program (3*k) (word k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Flare.Focus.Path.successor,ih,word,List.replicate_succ,Flare.Focus.step,
      append,List.replicate_append_replicate,word,
      show k/2+(1+k%2)=(k+1)/2+1 by omega,show 3*(k+1)=3*k+3 by omega]

theorem live (k : Nat) : Flare.Focus.Path.live program [true] k := by
  intro j _
  rw [exactTape,word,List.replicate_succ]
  exact fun e => List.cons_ne_nil _ _ e

theorem grows (k : Nat) : (state program [true] k).tape.length=k/2+1 := by
  rw [exactTape,cfg,word,List.length_replicate]

theorem reportAt (k : Nat) :
    target.marked (state program [true] k) ↔ k%2=1 := by
  rw [exactTape,Plan.Target.marked]
  change (Queue.phase program (3*k)=target.mark ∧ (word k).head?=some true) ↔ _
  rw [word,List.replicate_succ,List.head?_cons,and_iff_left rfl,Fin.ext_iff,position]
  rfl

theorem tag (a : Bool) : marked a ↔ a=true := by
  cases a
  · refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    cases i
    · exact Bool.false_ne_true (Option.some.inj h.2)
    exact Queue.silent (p:=target) (c:=CTS.next (CTS.initial program [false])) rfl _ h
  exact iff_of_true ⟨1,(reportAt 1).mpr rfl⟩ rfl

variable (n : Nat)

theorem report (k : Nat) : Binary.Report (sender n true) shape 1 k 0 ↔ k%2=1 :=
  (Binary.markedStep (sender n true) (p:=target) (loaded n true)
    (Binary.start _ (p:=program) (w:=[true]) rfl) k).symm.trans (reportAt k)

theorem start (a : Bool) : Binary.Report (sender n a) shape 1 1 0 ↔ a=true := by
  cases a
  · refine iff_of_false ?_ (by decide)
    intro h
    apply (tag false).mp _ |> Bool.false_ne_true
    exact ⟨1,(Binary.markedStep (sender n false) (p:=target) (loaded n false)
      (Binary.start _ (p:=program) (w:=[false]) rfl) 1).mpr h⟩
  exact (report n 1).trans (iff_of_true rfl rfl)

theorem reading (k : Nat) :
    let q := sender n true
    ∀i v,Binary.parse q 3 (q.row (age k)) i v=true ↔ k=i ∧ v=word k := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=sender n true) (w:=[true]) rfl (live k)
  dsimp only
  have h : (state program [true] k).tape=word k := congrArg CTS.Config.tape (exactTape k)
  rw [h] at e l
  exact Binary.parsed _ e l

theorem command (k : Nat) :
    let q := sender n true
    age k<age (k+1) ∧
      ∀d,Binary.Move q shape (q.row (age k)) d ↔ age k+d=age (k+1) := by
  obtain ⟨_,_,t,a,b,c,_⟩ := Binary.move (loaded n true) (w:=[true]) rfl (live (k+1))
  change age k+t=age (k+1) at c
  refine ⟨by omega,?_⟩
  intro d
  rw [←c,Nat.add_left_cancel_iff]
  exact b d

theorem launchTimes : age 0=0 ∧ age 1=9 ∧ age 2=59 ∧ age 3=127 ∧ age 4=519 :=
  by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
