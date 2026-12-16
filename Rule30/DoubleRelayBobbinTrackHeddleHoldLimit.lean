import Rule30.DoubleRelayBobbinTrackHeddleHoldAlarm
import Rule30.DoubleRelayBobbinTrackHeddleLink

/-! Two limits on retaining a raw bit at the Heddle receiver.
An unconstrained input immediately after a one admits two continuations
that merge everywhere after one tick. Even when the incoming bit is
followed by eight guard bits, no choice of them forces permanent
distinguishability on the register against all continuations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
open Center.Reverse (word short)
set_option Elab.async false

/-- Preserve everything below j. At j put b and above j put its complement. -/
def fork (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i<j then x i else if i=j then b else !b

theorem merge {x : Row} {j : Int} (h : x (j-1)=true) :
    Rule30.step (fork x j false)=Rule30.step (fork x j true) := by
  funext i
  by_cases l : i+1<j
  · simp [Rule30.step,fork,l,show i-1<j by omega,show i<j by omega]
  by_cases u : j+1<i
  · simp [Rule30.step,localRule,fork,show ¬i-1<j by omega,show ¬i<j by omega,
      show ¬i+1<j by omega,show i-1≠j by omega,show i≠j by omega,show i+1≠j by omega]
  rcases (show i=j-1 ∨ i=j ∨ i=j+1 by omega) with g|g|g
  · subst i
    simp [Rule30.step,localRule,fork,show j-1-1<j by omega,show j-1<j by omega,h]
  · subst i
    simp [Rule30.step,localRule,fork,show j-1<j by omega,show ¬j+1<j by omega,
      show j+1≠j by omega]
  subst i
  simp [Rule30.step,localRule,fork,show ¬j+1<j by omega,show j+1≠j by omega,
    show ¬j+1+1<j by omega,show j+1+1≠j by omega]

/-- No readout, even at a changing site, can recover the unrestricted
initial register from all positive-time observations. -/
theorem lost {x : Row} (h : Ready x) :
    (∀b,Ready (fork x 2 b) ∧ fork x 2 b 2=b) ∧
    ∀t>0,run (fork x 2 false) t=run (fork x 2 true) t := by
  refine ⟨fun b => ⟨h.replace (fun i l => by rw [fork,if_pos l]),rfl⟩,?_⟩
  intro t l
  have e : run (fork x 2 false) 1=run (fork x 2 true) 1 :=
    merge (x:=x) (j:=2) h.2.2.2
  rw [show t=1+(t-1) by omega,run_add,e,←run_add]

private def sweep (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => Link.next (sweep z n)

private theorem rounds {x : Row} {n u z : Nat} (h : Ready x)
    (a : Packet.Has x 2 (u+11*n) z) :
    Packet.Has (run x (11*n)) 2 u (sweep z n) := by
  induction n generalizing u with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add,sweep]
    apply Link.advance (h.returning n)
    exact ih (u:=u+11) (by rwa [show u+11+11*n=u+11*(n+1) by omega])

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem table : ∀z : Fin 512,sweep z 12%8=7 := by decide +kernel

private theorem top {x : Row} {z : Nat} (h : Ready x)
    (s : Packet.Has x 2 3 z) (m : z%2^3=7) : Safe x true := by
  have b (i : Nat) (l : i<3) : x (2+i)=(7:Nat).testBit i := by
    rw [←m,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact (s i l).symm
  exact high h ((b 0 (by decide)).trans (by decide))
    ((b 1 (by decide)).trans (by decide)) ((b 2 (by decide)).trans (by decide))

/-- Any setting of sites 2 through 10 enters the permanent high state
after twelve rounds with just 126 following zeros. Higher sites are free. -/
theorem erased {x : Row} (h : Ready x) (p : Packet.Has x 11 126 0) :
    Safe (run x 132) true := by
  have a : Packet.Has x 2 (3+11*12) (word x 2 9) := by
    intro i l
    by_cases v : i<9
    · exact Center.word_bit _ _ v
    have k := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) k)]
    have e := p (i-9) (by omega)
    rw [show (11:Int)+↑(i-9)=2+↑i by omega,Nat.zero_testBit] at e
    exact e
  have g := rounds (z:=word x 2 9) (u:=3) (n:=12) h a
  have t : sweep (word x 2 9) 12%2^3=7 := table ⟨word x 2 9,short x 2 9⟩
  exact top (h.returning 12) g t

/-- Even with an identical continuation on both branches, the two
register traces can agree at every tick from 132 onward. -/
theorem common {x : Row} (h : Ready x) (p : Packet.Has x 11 126 0) (t : Nat) :
    sample (set x false) (132+t)=sample (set x true) (132+t) := by
  have e (b : Bool) : Safe (run (set x b) 132) true := by
    apply erased (h.set b)
    intro i l
    rw [set,if_neg (by omega)]
    exact p _ l
  rw [sample,sample,run_add,run_add]
  exact ((e false).trace t).trans ((e true).trace t).symm

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
