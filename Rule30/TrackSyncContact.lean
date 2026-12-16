import Rule30.TrackSyncBoard

/-! At the common physical tick the selected ordinary tap is
the complement of the genuine generated head. Both possible
head values are at the same physical site. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue.Flare.Focus (rawOrigin)
open Ruler (frame)

theorem dark (u : Word) (r : Nat) (v : 3≤r) :
    (rawOrigin u).x ((rawOrigin u).tap r)=false := by
  let q := rawOrigin u
  have d : q.tap 0≤0 := by
    have t : q.tap 0≤q.d := by unfold Clock.tap;omega
    exact t
  have a : q.tap 1<q.tap 0 := q.decrease 0
  have b : q.tap 2<q.tap 1 := q.decrease 1
  have g := q.decreasing (show 2<r by omega)
  change frame (Queue.Flare.Focus.train u).seed 1 (q.tap r)=false
  rw [Ruler.frame]
  apply ((Queue.Flare.Focus.train u).start.after _).2
  change _<0-_
  omega

theorem complement (q : Clock) (u j : Nat) (o : u%2=1) (b : Bool) (v : Word)
    (d : q.x (q.tap (j+1))=false) :
    q.row (u*(Queue.launch j (b::v)+2^j)) (q.tap (j+1))=(!b) := by
  have t : Queue.launch j (b::v)+2^j=2^(j+1)*(3+b.toNat+4*Queue.body v) := by
    rw [Queue.formula,Queue.body,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1;omega
  rw [t,Nat.mul_left_comm u]
  have s := q.stride 0 (j+1) (u*(3+b.toNat+4*Queue.body v))
  rw [Nat.zero_add,q.zero,d,Nat.mul_mod,o,Nat.one_mul,Nat.mod_mod] at s
  rw [s]
  cases b
  · simp [show (3+4*Queue.body v)%2=1 by omega]
  simp [show (3+1+4*Queue.body v)%2≠1 by omega]

theorem readWords (q : Clock) (u j : Nat) (o : u%2=1) (b : Bool)
    (d : q.x (q.tap (j+1))=false) :
    q.row (u*(Queue.launch j (words b)+2^j)) (q.tap (j+1))=b := by
  obtain ⟨v,e⟩ := List.head?_eq_some_iff.mp (bit b)
  rw [e,complement q u j o _ _ d,Bool.not_not]

variable {h : Nat} {w : Word} {b : Bool}

theorem Good.sensed (g : Good h w b) :
    run (prepared h w).x (due h) ((prepared h w).tap (pin h)+↑(due h))=b := by
  have e : due h=(origin w).P*calendar h := by rw [g.base];rfl
  have f := congrFun (Queue.Flare.Focus.aged (origin w) (factor h w*start w)
    (calendar h)) ((origin w).tap (pin h))
  rw [Clock.row,TrackSingleton.period,Ruler.frame] at f
  rw [e,prepared,Queue.Flare.Focus.location,f]
  rw [←scaled g,←Nat.mul_add,g.total]
  exact readWords _ _ _ (factorOdd h w) _ (dark (message w) _ (by have := large h;omega))

theorem Good.cell (n : Nat) (g : Good h w b) :
    run (computer h w n).x (due h) (Solo.Gate.port (due h) n)=b := by
  rw [←placed (h:=h) (w:=w)]
  rw [computer,kept]
  change run (mount h w n).x (due h) ((mount h w n).tap (pin h)+↑(due h))=b
  rw [mount,Landing.sampled _ _ _ _ _ _ (Nat.le_refl _) (due h)]
  exact g.sensed

end Rule30.TrackSync
