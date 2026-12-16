import Rule30.QueueDialWeftAlarm

/-! Both paths place the physical head rank strictly inside the westbound route. The whole crossing fits inside a true marker append. -/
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
set_option maxHeartbeats 60000


def tap (u : Pairs) := (layout u).runner.tap (rank u)
def ray (u : Pairs) := tap u+↑(launch u)
def gap (u : Pairs) := (anchor u-ray u).toNat

variable (u : Pairs)

theorem base : (38+anchor u+39*↑(launch u))%143=47 := by
  unfold launch opening Lead.cost delay anchor Lead.anchor Lead.pin
  omega

theorem flank : Base (run (row u) (launch u)) (anchor u) 47 := by
  cases h : sameBits u
  · intro z g
    have s := blocked u h 0 z (by omega)
    rw [Nat.add_zero] at s
    rw [s]
    have := base u
    exact Flare.same (by omega)
  exact ((route u).2.1 h).2.2.1

private theorem falls (c : Clock) (k : Nat) : c.tap k+↑k<c.d := by
  induction k with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ k ih => have := c.decrease k;omega

theorem distant : ray u+(1238*↑u.length+382)≤anchor u := by
  have z : tap u+↑(rank u)<Lead.boundary u (station u)-↑(delay u) :=
    falls (layout u).runner (rank u)
  unfold rank index Lace.Mark.index Lead.boundary Lead.edge at z
  unfold ray launch opening Lead.cost anchor Lead.anchor
  omega

private theorem upper (c : Clock) (t k : Nat) (a : Int)
    (h : Binary.Drift.West (run c.x t) a 143) :
    a<c.tap (k+1)+↑t+4*↑(c.P*2^k) := by
  have v := Binary.Drift.rightmost h (Tide.moved c t (k+1))
  rw [Nat.pow_succ,←Nat.mul_assoc] at v
  omega

private theorem boardOf (q : Seal.Layout) : q.runner.x=q.board := rfl
private theorem periodOf (p : CTS.Program) (w : Word) (v : Pairs) (n h : Nat) :
    (Lead.layout p w v n h).runner.P=Seal.period p w := rfl

theorem near : anchor u-144<ray u+4*↑(unit u) := by
  let c := (layout u).runner
  have a : Binary.Drift.West (run c.x (launch u)) (anchor u-144) 143 := by
    refine ⟨by decide,?_⟩
    intro i h
    rw [boardOf,←installed,flank u _ (by omega),flank u _ (by omega)]
    exact Flare.same (by omega)
  have w := upper c (launch u) (index u) _ a
  have p : c.P=pace u := periodOf bob (Lace.Mark.input u) u (cycles u) 0
  rw [p] at w
  unfold ray tap rank unit
  exact w

theorem enough :
    1238*u.length+382≤gap u ∧ gap u≤4*unit u+144 ∧
    anchor u=ray u+↑(gap u) ∧ 65<ray u := by
  have h := distant u
  have g := near u
  have f := (large u).2.2
  have a : 61+286*↑(delay u)≤anchor u := by
    unfold delay anchor Lead.anchor Lead.pin station Lead.station
    omega
  have p : 1≤unit u := Nat.le_trans (by unfold index Lace.Mark.index;omega : 1≤index u) (large u).2.1
  unfold gap
  omega

theorem within (h : sameBits u=true) :
    launch u+gap u<visit u (rank u) := by
  have b := (enough u).2.1
  have c : 1300*u.length+428≤unit u := (large u).2.1
  have z := room u h
  unfold launch opening Lead.cost
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
