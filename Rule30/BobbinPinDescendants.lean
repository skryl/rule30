import Rule30.BobbinPinRay

/-! The growing 11 orbit carries distinct phase-one lineages at arbitrarily late launches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def addr (i k : Nat) := (clock true true).tap (i+1+k)
def site (i k : Nat) := point (time true true i) (addr i k)
def changed (i k : Nat) := QueueVeto.Frontier.Trace.edit (row true true)
    (time true true i) (site i k)
def baseline (i : Nat) (w : Word) := (clock true true).row
    (age i (w++[false])-age 0 (input true true)) (addr i w.length)

theorem tapBit (l : 2≤i) {d : Bool} {v : Word}
    (h : line source (input true true) i=w++d::v) :
    run (row true true) (time true true i) (site i w.length)=
      (baseline i w ^^ d) := by
  have a : age 0 (input true true)≤age i (w++[false]) := by
    have f := Nat.pow_le_pow_right (by decide : 0<2) l
    have g : 0<body (w++[false]) := by
      rw [Queue.Binary.appended]
      have := Nat.two_pow_pos w.length
      simp only [body,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.mul_one];omega
    have m := Nat.mul_le_mul f (show 7≤2*body (w++[false])+5 by omega)
    exact Nat.le_trans (by decide +kernel : age 0 (input true true)≤2^2*7) m
  have e := date true true (forever i)
  rw [h,Seam.difference] at e
  have b : elapsed true true i=age i (w++[false])-age 0 (input true true)+
      2^(i+1+w.length)*(d.toNat+2*body v) := by omega
  change moving true true i (addr i w.length)=_
  rw [seen,b,addr,Queue.Fast.Clock.stride]
  have q : decide ((d.toNat+2*body v)%2=1)=d := by
    cases d <;> simp [Bool.toNat] <;> omega
  rw [q]
  rfl

theorem order (g : i<j) : time true true i<time true true j :=
  Nat.mul_lt_mul_of_pos_left
    (Queue.Binary.earlier (loaded true true) rfl (forever j) g) (by decide : 0<rate)

theorem arrives (l : i≤j) :
    Rightmost (view (changed i (j-i) (time true true j)) (time true true j))
      (moving true true j) ((clock true true).tap (j+1)) := by
  let z := run (row true true) (time true true i)
  let s := site i (j-i)
  have h : Rightmost (CyclicScan.Duet.change z s true) z s := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true];simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have g : time true true i≤time true true j := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact Nat.le_refl _
    exact Nat.le_of_lt (order v)
  have f := h.after (time true true j-time true true i)
  unfold z s at f
  rw [←run_add,Nat.add_sub_of_le g,
    show site i (j-i)+↑(time true true j-time true true i)=
      point (time true true j) ((clock true true).tap (j+1)) by
      unfold site point addr;rw [show i+1+(j-i)=j+1 by omega];omega] at f
  rw [changed,QueueVeto.Frontier.Trace.edit,if_neg (by omega)]
  refine ⟨f.1,fun i b => f.2 _ ?_⟩
  unfold point;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
