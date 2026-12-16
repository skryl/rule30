import Rule30.DoubleRelayBobbinTrackHeddleForkInputs

/-! Three physical commands, each specified by two independent sites.
Equal digits launch. 01 proceeds to the next command and 10 suppresses
the rest. The three pairs share a single stationary port. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

abbrev Digit := Bool × Bool
abbrev Data := Fin 3 → Digit

def go (d : Digit) := !d.1 && d.2
def allow (d : Digit) := !d.1 || d.2
def equal (d : Digit) := d.1 == d.2

def Live (v : Data) (j : Fin 3) := ∀i : Fin 3,i.val<j.val → go (v i)=true

instance (v : Data) (j : Fin 3) : Decidable (Live v j) := by
  unfold Live;infer_instance

def answer (v : Data) : Option (Fin 3) :=
  if equal (v 0) then some 0 else if go (v 0) then
    if equal (v 1) then some 1 else if go (v 1) && equal (v 2) then some 2 else none
  else none

def turn (j : Fin 3) : Nat := match j.val with
  | 0 => 123
  | 1 => 189
  | _ => 229

def site (j : Fin 3) (b : Bool) : Int := match j.val with
  | 0 => if b then 429 else 344
  | 1 => if b then 565 else 470
  | _ => if b then 744 else 710

def payload (v : Data) : Nat :=
  0x219f70997a/4 ||| (1 <<< 298) |||
  ((v 0).1.toNat <<< 342) ||| ((v 0).2.toNat <<< 427) |||
  ((v 1).1.toNat <<< 468) ||| ((v 1).2.toNat <<< 563) |||
  ((v 2).1.toNat <<< 708) ||| ((v 2).2.toNat <<< 742)

def board (east : Row) (v : Data) := Settle.patch 2806 (payload v) east
def enter (east : Row) (v : Data) (j : Fin 3) := visit (board east v) (turn j-1)
def operand (v : Data) (j : Fin 3) := Settle.rounds (payload v) (turn j-1)

def data (a b c d e f : Bool) : Data := fun j =>
  match j.val with
  | 0 => (a,b)
  | 1 => (c,d)
  | _ => (e,f)

theorem values (v : Data) :
    data (v 0).1 (v 0).2 (v 1).1 (v 1).2 (v 2).1 (v 2).2=v := by
  funext j
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl

theorem selected (v : Data) (j : Fin 3) :
    answer v=some j ↔ Live v j ∧ equal (v j)=true := by
  have q : ∀a b c d e f : Bool,∀j : Fin 3,
      answer (data a b c d e f)=some j ↔
        Live (data a b c d e f) j ∧ equal (data a b c d e f j)=true := by decide +kernel
  rw [←values v];exact q _ _ _ _ _ _ _

theorem sites (east : Row) (v : Data) (j : Fin 3) :
    board east v (site j false)=(v j).1 ∧ board east v (site j true)=(v j).2 := by
  have q : ∀a b c d e f : Bool,∀k : Fin 3,
      let u := data a b c d e f
      (payload u).testBit (site k false-2).toNat=(u k).1 ∧
      (payload u).testBit (site k true-2).toNat=(u k).2 := by decide +kernel
  have bounds : ∀k : Fin 3,∀b : Bool,2≤site k b ∧ site k b<2+↑(2806:Nat) := by decide +kernel
  have l := bounds j false
  have r := bounds j true
  simp only [board,Settle.patch,install,if_neg (by omega : ¬site j false< -3),
    if_neg (by omega : ¬site j true< -3),if_neg (by omega : ¬site j false<2),
    if_neg (by omega : ¬site j true<2),if_pos l.2,if_pos r.2]
  rw [←values v]
  exact q _ _ _ _ _ _ _

private theorem single (b : Bool) (n k : Nat) : (b.toNat <<< n).testBit k =
    if n=k then b else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : n=k
  · subst k
    cases b <;> simp
  by_cases l : k<n
  · simp [h,show ¬k≥n by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show b.toNat<2^1 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (show 1≤k-n by omega)))]
  simp [h]

theorem shared (east : Row) (v w : Data) (i : Int) (a : ∀j b,i≠site j b) :
    board east v i=board east w i := by
  have a0 : i≠344 := a 0 false
  have a1 : i≠429 := a 0 true
  have a2 : i≠470 := a 1 false
  have a3 : i≠565 := a 1 true
  have a4 : i≠710 := a 2 false
  have a5 : i≠744 := a 2 true
  simp only [board,Settle.patch,install,payload,Nat.testBit_or,single]
  simp [show 342≠(i-2).toNat by omega,show 427≠(i-2).toNat by omega,
    show 468≠(i-2).toNat by omega,show 563≠(i-2).toNat by omega,
    show 708≠(i-2).toNat by omega,show 742≠(i-2).toNat by omega]

theorem initial (east : Row) (v : Data) : Guard (board east v) := by
  obtain ⟨h,p⟩ := Settle.launched 2806 (payload v) east
  refine Ripple.guarded h (q:=payload v) (fun i l => p i (by omega)) ?_
  have f : ∀a b c d e f : Bool,payload (data a b c d e f)%2^15=0x997a/4 := by
    decide +kernel
  rw [←values v]
  exact f _ _ _ _ _ _

theorem bounds (j : Fin 3) : 123≤turn j ∧ turn j≤229 := by
  revert j;decide +kernel

theorem loaded (east : Row) (v : Data) (j : Fin 3) :
    Ready (enter east v j) ∧ Has (enter east v j) 2 188 (operand v j) := by
  have l := bounds j
  obtain ⟨h,p⟩ := Settle.launched 2806 (payload v) east
  exact ⟨h.returning _,Settle.throughRounds h p _ _ (by omega)⟩

theorem observeAt (east : Row) (v : Data) (j : Fin 3) :
    run (enter east v j) 11=visit (board east v) (turn j) := by
  have l := bounds j
  rw [enter,←Ripple.nextVisit,show turn j-1+1=turn j by omega]

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
