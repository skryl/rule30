import Rule30.QueueDialWeftGain

/-! Every crossing edit spoils the calibrated low digits of all subsequent visits at and beyond the next command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000


private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {r : Int} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) r) (h : k≤n) (a : c.tap k≤r) (b : r≤c.d) :
    ¬parse c m x n v=true := by
  intro g
  have g' := (Coupler.Rank.shared q e g b
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

variable (u : Pairs) (m : Nat)

theorem rejected (l : 156≤m) (b : m≤gap u) :
    let q := layout u
    ∀n,rank u≤n → live bob (Lace.Mark.input u) n → contact u m≤visit u n → ∀s v,
      ¬parse q.runner s (q.sample (contact u m) (cell u m) n) n v=true := by
  intro q n h e t s v
  have z := q.changed (contact u m) (cell u m) n t
  rw [←q.active] at z
  have a : q.runner.tap (rank u)≤cell u m-↑(contact u m) := by
    change tap u≤_
    rw [location];omega
  have f : cell u m-↑(contact u m)≤q.runner.d := by
    change _≤Lead.boundary u (station u)-↑(delay u)
    unfold cell contact launch opening anchor Lead.anchor Lead.boundary Lead.edge
    omega
  exact reject (Binary.reaches (c:=q.runner) rfl e).2.1 z h a f

theorem spoiled (l : 156≤m) (b : m≤gap u) (h : sameBits u=true) :
    let q := layout u
    ∀n,rank u≤n → n≤Lace.Mark.endAt u.length → ∀s v,
      ¬parse q.runner s (q.sample (contact u m) (cell u m) n) n v=true := by
  intro q n g k
  have e := Lace.Mark.through u n (fun _ => k)
  apply rejected u m l b n g e
  have c := (date u m l b).2.2.2 h
  apply Nat.le_trans (Nat.le_of_lt c)
  rcases Nat.eq_or_lt_of_le g with w|w
  · rw [w];exact Nat.le_refl _
  exact Nat.le_of_lt (q.rising n _ e w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
