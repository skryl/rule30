import Rule30.QueueDialChoirVeto

/-! The same launch change reverses a later exact contact on the moving tap. It prevents the correct moving parse on the next command in every lane. -/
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


def crossing (u : Pairs) := launch u+Surge.cross (gap u)
def site (u : Pairs) := address u+↑(crossing u)

variable (u : Pairs) (p : Int)

theorem later : moment u p<crossing u := by
  have b := (enough u).1
  have h := small u p
  unfold crossing launch opening moment Surge.cross;omega

theorem within (h : sameBits u=true) (t : Nat) :
    crossing u<visit u t (Weft.rank u) := by
  have z := room u h t
  have b := enough u
  have w := Surge.earlier (gap u) (by omega)
  have g : 1300*u.length+428≤unit u := (large u).2.1
  unfold crossing launch opening Lead.cost;omega

theorem earlier (h : sameBits u=false) (t : Nat) :
    visit u t (Weft.index u)<delay u+t := by
  have l := Lace.Mark.length u
  rw [h,Bool.not_false,Bool.toNat_true] at l
  have b : Lace.Mark.errors u≠0 :=
    mt (Lace.Mark.bound u).2.mp (mt (Lace.Mark.agrees u).mpr (by rw [h];decide))
  have f : (Weft.tape u (Weft.index u)).length+1≤(template u.length).length := by
    rw [width,Weft.tape,Weft.index];omega
  have z := (Binary.bounds (Weft.tape u (Weft.index u))).2
  have a := (Binary.bounds (template u.length)).1
  have c := Nat.pow_le_pow_right (by decide : 0<2) f
  rw [visit,delay,cycles,epoch,Nat.add_comm _ t,←Nat.mul_assoc,←pace]
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_left _ (large u).1
  rw [age,age,←Weft.index]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem sample : run (row u) (crossing u) (site u)=sameBits u := by
  have b := enough u
  have a : site u=anchor u-↑(gap u)+↑(Surge.cross (gap u)) := by
    unfold site crossing ray at *;omega
  cases h : sameBits u
  · have y := Surge.earlier (gap u) (by omega)
    have p := bare u
    rw [a,show crossing u=opening u+5+(23+Surge.cross (gap u)) by unfold crossing launch;omega,
        ((route u).2 h).2 _ _ (by unfold place anchor Lead.anchor;omega)]
    rw [Flare.same (j:=47+40*↑(Surge.cross (gap u))-↑(gap u)) (by unfold launch at *;omega)]
    exact Surge.low (gap u) (by omega)
  rw [a,crossing,run_add]
  exact Surge.high ((route u).1 h).2 _ (by omega)

theorem reversed : trial u p (crossing u) (site u)=(!sameBits u) := by
  have e := (frontAt u p _ (Nat.le_of_lt (later u p))).1
  change trial u p (crossing u) (site u)≠run (row u) (crossing u) (site u) at e
  rw [sample] at e
  exact Bool.eq_not_of_ne e

private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) (c.tap k)) (h : k≤n) :
    ¬parse c m x n v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g (by unfold Clock.tap;omega)
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

theorem erasedAll (h : sameBits u=true) (t : Nat) (l : t<143) (n : Nat)
    (a : Weft.rank u≤n) (e : live bob (Lace.Mark.input u) n) (m : Nat) (v : Word) :
    ¬parse (runner u t) m (altered u p (visit u t n)) n v=true := by
  have y : visit u t (Weft.rank u)≤visit u t n := by
    rcases Nat.eq_or_lt_of_le a with b|b
    · rw [b];exact Nat.le_refl _
    have w := Binary.earlier (ready u t l) rfl e b
    change age (Weft.rank u) (Weft.tape u (Weft.rank u))-_ < age n (Weft.tape u n)-_ at w
    unfold visit
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have z := frontAt u p (visit u t n) (by have := later u p;have := within u h t;omega)
  rw [←view u t n e,←rank u t] at z
  exact reject (Binary.reaches (c:=runner u t) rfl e).2.1 z a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
