import Rule30.TrackLyricRelease
import Rule30.PentaTollEastStrikeGridMemory

/-! A second option tolerates one unrelated armed high, at any date.
The first armed high sets a physical register. Subsequent armed highs
alone produce reports. The two highs may be arbitrarily far apart. -/
namespace Rule30.TrackLyric.Confirm
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Toll.East.StrikeGrid
open Latch (granted)
open Sender (patch delivered accepted after input Frequent East)
open Release (mount requested)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1500

def control (i : Nat) : Memory.Command := if i%14=5 then (3,14) else (4,10)

theorem repeats : Controller.Repeats control 0 14 := by
  refine ⟨by decide,fun i _ => ?_⟩
  simp [control,show (i+14)%14=i%14 by omega]

def install := mount (Memory.install control false 0 14)

theorem literal (aux : Word → Word) (u : Word) :
    East ((install aux).row u) u (aux u) := by
  rw [install,Release.mountRow]
  exact Memory.east repeats false (patch u (aux u))

theorem save (i : Nat) (q b : Bool) :
    Memory.write (control i) q b=true ↔ q=true ∨ i%14=5 ∧ b=true := by
  have on : ∀q b,Memory.write (3,14) q b=(q || b) := by decide +kernel
  have off : ∀q b,Memory.write (4,10) q b=q := by decide +kernel
  by_cases h : i%14=5
  · simp [control,h,on]
  simp [control,h,off]

theorem saved (x : Row) (i : Nat) :
    Memory.register control x false i=true ↔ ∃j,j<i ∧ granted x j := by
  induction i with
  | zero => simp [Memory.register]
  | succ i ih =>
    rw [Memory.register,save,ih]
    constructor
    · rintro (⟨j,l,a⟩|a)
      · exact ⟨j,by omega,a⟩
      exact ⟨i,by omega,a⟩
    rintro ⟨j,l,a⟩
    by_cases e : j=i
    · subst j;exact .inr a
    exact .inl ⟨j,by omega,a⟩

theorem enabled (x : Row) (i : Nat) :
    Memory.event control x false i=true ↔ granted x i ∧ ∃j,j<i ∧ granted x j := by
  have on : ∀q b,Memory.test (3,14) q b=(b && q) := by decide +kernel
  have off : ∀q b,Memory.test (4,10) q b=false := by decide +kernel
  rw [←saved,Memory.event,control]
  by_cases h : i%14=5
  · rw [if_pos h,on,Bool.and_eq_true]
    simp only [granted,h,true_and,Memory.pickup]
  rw [if_neg h,off]
  simp [granted,h]

theorem reports (aux : Word → Word) (u : Word) (t : Nat) :
    let x := (install aux).row u
    Penta.Toll.East.StrikeGrid.single x t ↔ ∃i,t=524288*i+70515 ∧ granted x i ∧ ∃j,j<i ∧ granted x j := by
  dsimp only
  rw [install,Release.mountRow]
  have a := Memory.unedited repeats false (patch u (aux u))
  refine ((a.2.1 t).trans (a.2.2 t)).trans ?_
  apply exists_congr
  intro i
  exact and_congr Iff.rfl (enabled _ i)

def OneError (P : CTS.Program) (x : Row) (n m : Nat)
    (keep : Nat → Bool) (delay : Nat → Nat) (bad : Nat) :=
  (∀i,granted x i → i≠bad → requested P x n m keep delay i) ∧
  (∀i,requested P x n m keep delay i → granted x i)

variable {P : CTS.Program} {u : Word} {aux : Word → Word}
  {keep : Nat → Bool} {delay : Nat → Nat} {bad : Nat}
  (q : TrackDuet.Ongoing P u)
  (w : OneError P ((install aux).row u) u.length (aux u).length keep delay bad)

include q w in
theorem sound (t : Nat) (r : Sender.after ((install aux).row u) t) :
    ∃k,keep k=true ∧ (line P u k).length≤10 := by
  obtain ⟨s,_,e⟩ := r
  obtain ⟨i,_,a,j,l,b⟩ := (reports aux u s).mp e
  have pick : ∃r,requested P ((install aux).row u) u.length (aux u).length keep delay r := by
    by_cases z : i=bad
    · exact ⟨j,w.1 _ b (by omega)⟩
    exact ⟨i,w.1 _ a z⟩
  obtain ⟨_,p,k,f,rfl⟩ := pick
  exact ⟨k,f,(accepted (literal aux u) q k (delay k)).mp p⟩

include q w in
theorem active (f : Frequent keep)
    (h : ∃k,∀j,(line P u (k+40*j)).length=8) (t : Nat) :
    Sender.after ((install aux).row u) t := by
  obtain ⟨k,v⟩ := h
  have progress (n : Nat) : ∃i,n≤i ∧ granted ((install aux).row u) i := by
    obtain ⟨j,e⟩ := f (k+40*n)
    rw [show k+40*n+40*j=k+40*(n+j) by omega] at e
    let r := k+40*(n+j)
    let i := delivered P ((install aux).row u) u.length (aux u).length delay r
    have l : (line P u r).length≤10 := Nat.le_trans (Nat.le_of_eq (v (n+j))) (by decide)
    refine ⟨i,?_,w.2 i ⟨(accepted (literal aux u) q r (delay r)).mpr l,r,e,rfl⟩⟩
    have d := Sender.lower P u r
    have b := Sender.limits (TrackChorus.A P u r)
    rw [show i=delivered P ((install aux).row u) u.length (aux u).length delay r by rfl,
      delivered,Sender.offer,Sender.age (literal aux u) q]
    omega
  obtain ⟨j,_,a⟩ := progress 0
  obtain ⟨i,l,b⟩ := progress (j+t+1)
  exact ⟨524288*i+70515,by omega,(reports aux u _).mpr ⟨i,rfl,b,j,by omega,a⟩⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : OneError program ((install aux).row (Sender.input p s))
      (Sender.input p s).length (aux (Sender.input p s)).length keep delay bad)
    (f : Frequent keep) (t : Nat) :
    Sender.after ((install aux).row (Sender.input p s)) t ↔ Two.CM.Terminates p s := by
  have g := DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have a : TrackDuet.Ongoing program (Sender.input p s) := g.ongoing
  refine Iff.trans ?_ ((Two.CM.correct p s).trans (Two.CM.partialRun p s))
  constructor
  · intro e
    obtain ⟨k,_,l⟩ := sound a h t e
    exact Classical.byContradiction (fun n => Nat.not_lt.mpr l (TrackAria.silence g n k))
  exact fun e => active a h f (TrackAria.repeating g e) t

end Rule30.TrackLyric.Confirm
