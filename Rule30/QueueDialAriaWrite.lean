import Rule30.QueueDialAriaVeto

/-! Both vetoes occur inside the generated write. The receipt veto leaves the active voltage intact while breaking later command parses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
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
open Cantor (layout boost pace count address slot bundle delay row stride crossing)
open TrackSignal.West (Contact PairHit)


variable (P w : Word) (h j t : Nat)
local notation "input" => Weave.input

theorem write (l : j≤h) (e : Cantor.Warn P w j) :
    let x := input w
    date P x h j t j+stride P x h j=target P x h j t ∧
    date P x h j t (j+1)=target P x h j t+524288*stride P x h j := by
  have z := recentered P (input w) h j t l (j+1)
  rw [(Cantor.writes P w h j t l e).2] at z
  refine ⟨(recentered P (input w) h j t l j).trans (Cantor.writes P w h j t l e).1,?_⟩
  unfold target;omega

theorem within (l : j≤h) (e : Cantor.Warn P w j) :
    crossing P (input w) h j<date P (input w) h j t (j+1) := by
  have b := Cantor.spaced P (input w) h j
  have y := Surge.earlier (Cantor.gap P (input w) h j) (by omega)
  have a := (Cantor.large P (input w) h j l).2.1
  unfold boost at a
  rw [(write P w h j t l e).2]
  unfold crossing Cantor.launch Cantor.opening target;omega

theorem cleared (l : j≤h) (e : Cantor.Warn P w j) (u : t<143) (n : Nat)
    (b : j+3≤n) (a : live (program P) (input w) n) (m : Nat) (v : Word) :
    ¬parse (clock P (input w) h j t) m (readingAt P (input w) h j (date P (input w) h j t n)) n v=true := by
  have y : date P (input w) h j t (j+1)≤date P (input w) h j t n := by
    have q := Binary.earlier (ready P (input w) h j t l u) rfl a (by omega : j+1<n)
    change age (j+1) (tapeAt (program P) (input w) (j+1))-_ < age n (tapeAt (program P) (input w) n)-_ at q
    unfold date
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have z := rightmost P (input w) h j (date P (input w) h j t n)
    (by have := bounded P (input w) h j 139 l;have := Cantor.later P (input w) h j l
        have := within P w h j t l e;unfold tick;omega)
  rw [←view P (input w) h j t n a,←rank P (input w) h j t] at z
  let c := clock P (input w) h j t
  intro g
  have r := (Coupler.Rank.shared (Binary.reaches (c:=c) rfl a).2.1 z g
    (by unfold c Clock.tap;omega) (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp
      (by rw [Binary.digit,Binary.digit])
  have p := c.decrease (j+1)
  have q := c.decrease (j+2)
  have d := c.decreasing (by omega : j+3<n+1)
  change c.tap (j+2)<c.tap (j+1) at p
  change c.tap (j+3)<c.tap (j+2) at q
  change c.tap (j+1)-2≤c.tap (n+1) at r
  omega

theorem terminal (l : j≤h) (u : t<143) (a : Track.Approaches P w) (g : 0<P.length) (e : Cantor.Warn P w j) :
    let x := input w
    let s := date P x h j t (j+30)
    s<Cantor.due P x h ∧
    parse (clock P x h j t) (raw (program P)).length (frame (row P x h) s) (j+30) []=true ∧
    ∀m v,¬parse (clock P x h j t) m (readingAt P x h j s) (j+30) v=true := by
  obtain ⟨z,r⟩ := Cantor.lifetime P w j a g e
  have v : tapeAt (program P) (input w) (j+30)=[] := (z _).mpr (Nat.le_refl _)
  have d := Cantor.laterThan P (input w) h j t l u (by omega) v
  rw [←recentered P (input w) h j t l] at d
  exact ⟨by omega,(reading P (input w) h j t _ r _ _).mpr ⟨rfl,v.symm⟩,
    cleared P w h j t l e u _ (by omega) r⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
