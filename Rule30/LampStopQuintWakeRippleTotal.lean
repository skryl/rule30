import Rule30.LampStopQuintWakeActTotal
import Rule30.LampStopQuintWakeRippleLink

/-!
The live sum of an independent three-literal launch becomes the
carry input of an arbitrarily long addition in the same evolution.
The launch also exposes its own majority bit. No computed value
occurs in the subsequent operand preparation.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Total
open Act.Total (out)
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def board (m : Nat) (b c d : Bool) (w : List Digit) :=
  Link.connect (Act.Total.load (m+39) b c d) m w

def value (x : Row) (m : Nat) := run x 6840 (Meet.start m+75)
def extra (x : Row) (m : Nat) := run x 6840 (Meet.start m+314)

variable {m : Nat} {b c d : Bool}

theorem generated (a : 19≤m) (b c d : Bool) :
    Meet.Generated (Act.Total.load (m+39) b c d) m b (out b c d) := by
  refine ⟨a,?_,?_⟩
  · intro j u
    rw [Act.Total.load,if_neg (by unfold Meet.origin at u;omega)]
  have q := Act.Total.fire (Act.Total.installed (m+39) b c d)
  rw [show (60:Int)*↑(m+39:Nat)-2280=Meet.start m by unfold Meet.start;omega] at q
  exact q

theorem literals (m : Nat) (b c d : Bool) (w : List Digit) :
    let x := board m b c d w
    let j := Meet.origin m
    x (j+9)=b ∧ x (j+20)=c ∧ x (j+36)=d ∧
    ∀r, r≠j+9 → r≠j+20 → r≠j+36 → x r=board m false false false w r := by
  obtain ⟨l,r,t,_⟩ := Act.Total.literals (m+39) b c d
  unfold board Link.connect Meet.plan
  dsimp only
  rw [if_neg (by unfold Meet.origin;omega),if_neg (by unfold Meet.origin;omega),
    if_neg (by unfold Meet.origin;omega)]
  refine ⟨l,r,t,?_⟩
  intro j q g z
  split
  · rfl
  rw [Act.Total.load,Act.Total.load]
  split
  · unfold Meet.origin at q g z
    rw [Act.Total.rest _ _ _ _ (by omega) (by omega) (by omega)]
  rfl

theorem raw (a : 19≤m) (b c d : Bool) (w : List Digit) :
    let x := board m b c d w
    value x m=lo (out b c d) ∧ extra x m=hi (out b c d) := by
  have h := (generated a b c d).placed.taps
  dsimp only [value,extra,board,Link.connect]
  rw [Meet.front (by unfold Meet.start Meet.date;omega),
    Meet.front (by unfold Meet.start Meet.date;omega)]
  exact ⟨h.2.1,h.2.2.1⟩

theorem input (a : 19≤m) (b c d : Bool) (w : List Digit) :
    let x := board m b c d w
    value x m=(b ^^ c ^^ d) ∧
    b.toNat+c.toNat+d.toNat=2*(extra x m).toNat+(value x m).toNat := by
  obtain ⟨u,v⟩ := raw a b c d w
  dsimp only
  rw [u,v]
  exact ⟨Act.Total.low b c d,Act.Total.add b c d⟩

theorem copied (a : 19≤m) (b c d : Bool) (w : List Digit) :
    let x := board m b c d w
    run x (Meet.finish m) (-405)=value x m := by
  have h := generated a b c d
  dsimp only
  rw [(raw a b c d w).1,board,Link.handoff h,slide,
    east _ _ _ (by omega)]
  exact (Link.copy h).probes.2.1

theorem read (a : 19≤m) (b c d : Bool) (u : List Digit) (p : Digit) (w : List Digit) :
    let x := board m b c d (u++p::w)
    run x (Meet.finish m+(time u+1352)) (-860-↑(distance u))=
      sum (carry (value x m) u) p := by
  dsimp only
  rw [(raw a b c d (u++p::w)).1]
  exact Link.read (generated a b c d) u p w

theorem finish (a : 19≤m) (b c d : Bool) (w : List Digit) :
    let x := board m b c d w
    Pair (run x (Meet.finish m+time w)) (-↑(distance w)-480) true (carry (value x m) w) := by
  dsimp only
  rw [(raw a b c d w).1]
  exact Link.finish (generated a b c d) w

theorem alarm (a : 19≤m) (b c d : Bool) (w : List Digit)
    (n : Nat) (l : 5*(Meet.finish m+time w)+16≤60*n) :
    let x := board m b c d w
    let z := Meet.Filter.translated x (-↑(distance w)-480) n
    Meet.Filter.rings (Meet.Filter.close (Meet.finish m+time w+180*n) z) ↔
      2^w.length ≤ (b ^^ c ^^ d).toNat+operand Prod.fst w+operand Prod.snd w := by
  have h := finish a b c d w
  have e : (Meet.finish m+time w)%12=0 := by
    have := clock w
    unfold Meet.finish Meet.duration Meet.date
    omega
  have q := Meet.Filter.receive h e l
  dsimp only
  rw [q,overflow,(input a b c d w).1]

end Rule30.LampStop.Quint.Wake.Ripple.Total
