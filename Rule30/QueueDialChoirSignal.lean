import Rule30.QueueDialChoirTime

/-! The same ordinary detector is exact on every input. A live positive write spans the full travel to the shared rank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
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
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


def ray (u : Pairs) := address u+↑(launch u)
def gap (u : Pairs) := (anchor u-ray u).toNat
def alarm (u : Pairs) := ∃t,double (trace (row u) 2) t

variable (u : Pairs)

theorem route :
    (sameBits u=true →
      Hit (trace (row u) 2) (due u) ∧
      Flare.Cut.PulseAt (run (row u) (launch u)) (anchor u) false) ∧
    (sameBits u=false →
      Quiet (trace (row u) 2) ∧
      ∀s z,z<place u-9 → run (row u) (opening u+5+s) z=
        Flare.bit (38+z+39*↑(opening u+5+s:Nat))) := by
  rw [installed]
  have a := (Lead.routed bob (bundle u) u (cycles u) 0).2
  exact ⟨fun h => ⟨(a.1 h).1,(a.1 h).2.2⟩,fun h => ⟨(a.2 h).1,(a.2 h).2.2⟩⟩

theorem detects : alarm u ↔ Lace.Mark.Stops u := by
  rw [←Weft.equivalent,alarm]
  constructor
  · rintro ⟨t,w⟩
    cases h : sameBits u
    · exact False.elim (((route u).2 h).1.absent _ w)
    rfl
  exact fun h => ⟨_,((route u).1 h).1.first.1⟩

theorem bare : (38+anchor u+39*↑(launch u))%143=47 := by
  unfold launch opening Lead.cost delay anchor Lead.anchor Lead.pin
  omega

theorem flank : Base (run (row u) (launch u)) (anchor u) 47 := by
  cases h : sameBits u
  · intro z g
    rw [show launch u=opening u+5+23 by unfold launch;omega,
        ((route u).2 h).2 _ _ (by unfold place anchor Lead.anchor at *;omega)]
    have := bare u
    exact Flare.same (by unfold launch at *;omega)
  exact ((route u).1 h).2.1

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
  have z : address u+↑(Weft.rank u)<Lead.boundary u (station u)-↑(delay u) :=
    falls (layout u).runner (Weft.rank u)
  unfold Weft.rank Weft.index Lace.Mark.index Lead.boundary Lead.edge at z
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
  have w := upper c (launch u) (Weft.index u) _ a
  have p : c.P=period u := periodOf bob (bundle u) u (cycles u) 0
  have b : anchor u-144<ray u+4*↑(period u*2^Weft.index u) := by
    rw [p] at w
    exact w
  unfold unit pace
  rw [Nat.mul_assoc]
  omega

theorem enough :
    1238*u.length+382≤gap u ∧ gap u≤4*unit u+144 ∧
    anchor u=ray u+↑(gap u) ∧ 65<address u+↑(delay u) := by
  have h := distant u
  have g := near u
  have f := (large u).2.2.2
  have a : 61+286*↑(delay u)≤anchor u := by
    unfold delay anchor Lead.anchor Lead.pin station Lead.station
    omega
  have p : 1300*u.length+428≤unit u := (large u).2.1
  unfold gap ray launch opening Lead.cost at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
