import Rule30.TrackLyricIntervalCycle
import Rule30.DoubleRelayBobbinTrackLatchRules

/-! An exact terminal criterion for the literal eight-rule tag system.
Only letters 2, 6, 10, ... are constrained. All other letters are free.
The qualifying three highs are actual head bits ten commands apart. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave (State Machine)
set_option Elab.async false
set_option maxHeartbeats 1200000

def ones (a : Nat) : Word := List.replicate a true
def band (a b c : Nat) : Word := ones a ++ Z b ++ ones c
def selected (w : Word) := pick 4 2 w
def produced (s : Word) := false::s.flatMap (emit (payload++[false]))
def source (w : Word) := CTS.initial (Latch.table payload) (Weave.input w)
def rings (w : Word) := ∃j,Triple (source w) j

theorem size : (Latch.table payload).size=8 := rfl

theorem second (w : Word) (h : w.length%4=1) :
    step.state (false,w) 2=(false,produced (selected w)) :=
  Latch.selected payload w 0 h

theorem on (a : Nat) (s : Word) : produced (ones a++s)=four a (produced s) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [ones,List.replicate_succ,List.cons_append,←ones,four]
    change _=false::false::true::false::four a (produced s)
    rw [←ih]
    rfl

theorem off (b : Nat) (s : Word) : produced (Z b++s)=gap b (produced s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Z,List.replicate_succ,List.cons_append,←Z,gap,
      show Z (b+1)=false::Z b from List.replicate_succ,List.cons_append]
    change _=false::gap b (produced s)
    rw [←ih]
    rfl

theorem result (a b c : Nat) : produced (band a b c)=block a b c := by
  rw [band,List.append_assoc,on,off]
  have e : produced (ones c)=four c [false] := by simpa only [List.append_nil] using on c []
  rw [e]
  rfl

variable {w : Word} {a b c : Nat}

theorem sweep (h : w.length%4=1) (e : selected w=band a b c) :
    step.state (false,w) 2=(false,block a b c) := by rw [second w h,e,result]

theorem routed (h : w.length%4=1) (e : selected w=band a b c) (l : 0<b) :
    ∃j,∀i,iterateSource CTS.next (source w) (j+40*i)=Latch.seed payload ∧
      Triple (source w) (j+40*i) := by
  have g := reaches (false,w) 2 (by rw [sweep h e];exact interval _ _ _ l)
  obtain ⟨k,u⟩ := g
  apply Latch.periodic payload (false,w)
  exact ⟨k,by rw [show (Latch.machine payload).state (false,w) k=_ from u];rfl⟩

theorem nonshort (h : w.length%4=1) (e : selected w=band a 0 c) (l : 5≤w.length)
    (k : Nat) : 2≤(step.state (false,w) k).2.length := by
  have v := congrArg List.length e
  simp only [selected,pick_length,band,List.length_append,ones,Z_length,
    List.length_replicate] at v
  cases k with
  | zero => exact show 2≤w.length by omega
  | succ k =>
    cases k with
    | zero =>
      change 2≤((Latch.machine payload).turn (false,w)).2.length
      rw [Latch.halve,thin_length]
      omega
    | succ k =>
      rw [show k+1+1=2+k by omega,Machine.advance,sweep h e]
      exact thick _ _ (by omega) _

theorem criterion (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length) :
    rings w ↔ 0<b := by
  constructor
  · rintro ⟨j,r⟩
    by_cases z : b=0
    · subst b
      exact False.elim (Latch.quiet payload (false,w) (nonshort h e l) j r)
    omega
  intro g
  obtain ⟨j,t⟩ := routed h e g
  exact ⟨_,(t 0).2⟩

theorem tails (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (cut : Nat) : (∃j,cut≤j ∧ Triple (source w) j) ↔ 0<b := by
  constructor
  · rintro ⟨j,_,t⟩
    exact (criterion h e l).mp ⟨j,t⟩
  intro g
  obtain ⟨j,t⟩ := routed h e g
  exact ⟨j+40*cut,by omega,(t cut).2⟩

end Rule30.TrackLyric.Interval
