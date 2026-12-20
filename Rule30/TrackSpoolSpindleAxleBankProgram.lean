import Rule30.TrackSpoolSpindleAxleBankSource

/-!
On every valid frame the same initial row carries the current
eight-phase command, the emitted next-letter bit, the repeated
bank, and the stationary all-time detector for its terminal state.
One program word is supplied per boundary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 950000
set_option maxRecDepth 6200
set_option Elab.async false

def seed (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  system P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) w v n
def snapshot (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n i : Nat) :=
  let r := Pass.depth w
  let a := Tap.position w j
  Tap.observe P (ordinary P r (Reel.echo P r f) a w v n) r a w.length i
def Executes (x : Row) (T u L : Nat) (z : Int) (b : Bool) (v : List Entry) (n : Nat) :=
  let m := v.length
  let y := view x (-offset T m n)
  Input x u (z+6+↑u-offset T m n) b v ∧
    (∀p r,v=p++r → Control x (epoch T m p.length) (location T m n p.length) (eval p b) r) ∧
    ∀p e w,v=p++e::w → ∀k,
      let j := line (register T m) p.length
      y (read j)=e.2 ∧ Visit (frame y (readTime T L m p.length k)) j (eval p b) e w
def Physical (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  let r := Pass.depth w
  let m := P.length+1
  Executes (seed P w f j v n) (date P r m) (Reel.tick r 0)
    (eastSize P w r m) (probe P r m 0) (Tap.signal w j) v n
def Full (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  (∀i,i≤Reel.limit w → snapshot P w f j v n i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Physical P w f j v n

variable {P w : Word} {k : Nat}

theorem physical (g : P[0]?=some true) (w : Word) (f : Reel.Mask)
    (j : Nat) (v : List Entry) (n : Nat) : Physical P w f j v n := by
  obtain ⟨l,o⟩ := Tap.accepted w j
  have h := selected (D:=Reel.echo P (Pass.depth w) f) (w:=w) l o g
  refine ⟨h.input v n,?_,?_⟩
  · intro p r e
    subst v
    exact h.boot.alarm p r n
  intro p e r t k
  subst v
  exact h.boot.repeated n p e r k

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) : Full P w f j v n := by
  refine ⟨?_,physical g w f j v n⟩
  intro i l
  exact ((installed P (Pass.depth w) (Reel.echo P (Pass.depth w) f)
    (Tap.position w j) w v n).same l).trans (Reel.through P f h l)

theorem query (g : P[0]?=some true) (w : Word) (f : Reel.Mask) (j : Nat)
    (v : List Entry) (n : Nat) :
    Station.reports (seed P w f j v n) ↔ eval v (Tap.signal w j)=true :=
  (physical g w f j v n).1.2.1

theorem next {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {u : List α}
    (g : Track.Ready c u) (e : Forecast.Front a c u w)
    (f : Reel.Mask) (x : α) (v : List Entry) (n : Nat) :
    let j := Forecast.address a x
    Full (a.program c) w f j v n ∧
    (Tap.signal w j=true ↔ (Track.step c u)[0]?=some x) ∧
    (Station.reports (seed (a.program c) w f j v n) ↔ eval v (Tap.signal w j)=true) := by
  have h := (Forecast.projection a c ne g e).1
  exact ⟨complete (Herald.starts a c) h f _ v n,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g e x),query (Herald.starts a c) _ _ _ _ _⟩

end Rule30.TrackSpool.Spindle.Axle.Bank
