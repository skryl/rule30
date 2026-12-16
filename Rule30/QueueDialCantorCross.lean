import Rule30.QueueDialCantorSource

/-! For a live warning, the carrier crosses the exact running head before its X0 append completes. A diagnostic change at this command's launch reverses the later crossing too. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


variable (P w : Word) (h j : Nat)
def crossing := launch P w h+Surge.cross (gap P w h j)
def site := address P w h j+↑(crossing P w h j)

theorem later (_l : j≤h) : delay P w h+count h<crossing P w h j := by
  have a := (spaced P w h j).2.1
  unfold crossing launch opening Surge.cross;omega

theorem sample : run (row P w h) (crossing P w h j) (site P w h j)=Quota.checked P w h := by
  have b := spaced P w h j
  have a : site P w h j=anchor P w h-↑(gap P w h j)+↑(Surge.cross (gap P w h j)) := by
    unfold site crossing ray at *;omega
  by_cases e : Quota.window P w h
  · rw [(Quota.check _ _ _).mpr e,a,crossing,run_add]
    exact Surge.high ((route P w h).1 e).2 _ (by omega)
  have y := Surge.earlier (gap P w h j) (by omega)
  have p := bare P w h
  rw [Bool.eq_false_iff.mpr (mt (Quota.check _ _ _).mp e),a,
    show crossing P w h j=opening P w h+5+(23+Surge.cross (gap P w h j)) by unfold crossing launch;omega,
    ((route P w h).2 e).2 _ _ (by unfold anchor;omega)]
  rw [Flare.same (j:=47+40*↑(Surge.cross (gap P w h j))-↑(gap P w h j)) (by unfold launch at *;omega)]
  exact Surge.low (gap P w h j) (by omega)

theorem reversed (l : j≤h) :
    trial P w h j (crossing P w h j) (site P w h j)=(!Quota.checked P w h) := by
  have e := (frontAt P w h j _ (Nat.le_trans (Nat.le_of_lt (range P w h j l))
    (Nat.le_of_lt (later P w h j l)))).1
  change trial P w h j (crossing P w h j) (site P w h j)≠run (row P w h) (crossing P w h j) (site P w h j) at e
  rw [sample] at e
  exact Bool.eq_not_of_ne e

local notation "input" => Weave.input

theorem within (l : j≤h) (e : Warn P w j) (t : Nat) :
    crossing P (input w) h j<instant P (input w) h j t (j+1) := by
  have b := spaced P (input w) h j
  have y := Surge.earlier (gap P (input w) h j) (by omega)
  have a := (large P (input w) h j l).2.1
  unfold boost at a
  rw [(writes P w h j t l e).2]
  unfold crossing launch opening;omega

theorem erased (l : j≤h) (e : Warn P w j) (a : live (program P) (input w) j)
    (m k : Nat) (v : Word) :
    ¬parse (runner P (input w) h j (lane P (input w) h j)) m
      (altered P (input w) h j (moment P (input w) h j)) k (true::v)=true := by
  let t := lane P (input w) h j
  have z := (Binary.reaches (c:=runner P (input w) h j t) rfl a).2.1
  change _=age j (tapeAt (program P) (input w) j) at z
  rw [(output P w j e).1,Track.Timing.ten] at z
  apply Binary.noHead z
  have n : instant P (input w) h j t j=moment P (input w) h j := (writes P w h j t l e).1
  rw [view P (input w) h j t j a,n,rank]
  exact frontAt P (input w) h j _ (Nat.le_refl _)

private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) (c.tap k)) (h : k≤n) :
    ¬parse c m x n v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g (by unfold Clock.tap;omega)
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

theorem erasedAll (l : j≤h) (e : Warn P w j) (t : Nat) (u : t<143) (n : Nat)
    (b : j+1≤n) (a : live (program P) (input w) n) (m : Nat) (v : Word) :
    ¬parse (runner P (input w) h j t) m (altered P (input w) h j (instant P (input w) h j t n)) n v=true := by
  have y : instant P (input w) h j t (j+1)≤instant P (input w) h j t n := by
    rcases Nat.eq_or_lt_of_le b with r|r
    · rw [r];exact Nat.le_refl _
    have q := Binary.earlier (ready P (input w) h j t l u) rfl a r
    change age (j+1) (tapeAt (program P) (input w) (j+1))-_ < age n (tapeAt (program P) (input w) n)-_ at q
    unfold instant
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have z := frontAt P (input w) h j (instant P (input w) h j t n)
    (by have := range P (input w) h j l;have := later P (input w) h j l;have := within P w h j l e t;omega)
  rw [←view P (input w) h j t n a,←rank P (input w) h j t] at z
  exact reject (Binary.reaches (c:=runner P (input w) h j t) rfl a).2.1 z b

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
