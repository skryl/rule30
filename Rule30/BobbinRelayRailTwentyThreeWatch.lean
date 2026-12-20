import Rule30.BobbinRelayRailTwentyThreeBreak

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
A nine-cell local test of the moving 23-clock array. The seven western
cells distinguish all 46 possible phases, including the stored bit.
The two eastern cells can therefore be checked on each ordinary tick
without knowing the current time or original bit.
-/

abbrev View := Fin 9 → Bool
abbrev State := Bool × Fin 23

def seen (x : Row) (p : Int) : View := fun j => x (p-171-↑j.val)

def advance (l : Nat) : Trace → Nat → Nat
  | [],w => w%2^(l+2)
  | q::t,w => advance l t (Repeat.nextBits q w)

theorem part {l w z : Nat} {t : Trace} (h : check l t w z=true) (i : Nat) :
    check l (t.take i) w (advance l (t.take i) w)=true := by
  induction t generalizing i w with
  | nil => simp [check,advance]
  | cons q t ih =>
    simp only [check,Bool.and_eq_true] at h
    cases i with
    | zero => simp [check,advance]
    | succ i =>
      rw [List.take_succ_cons,advance,check,Bool.and_eq_true]
      exact ⟨h.1,ih h.2 i⟩

def code (s : State) : View :=
  fun j => (advance 370 (clock.take s.2.val) (tile s.1)).testBit (170+j.val)

def state (b : Bool) (t : Nat) : State := (phase b (t/23),⟨t%23,by omega⟩)

theorem during {x : Row} {p : Int} {a : Data} (h : mounted x p a) (i : Nat) (d : Fin 23) :
    seen (run x d.val) (p+↑d.val-372*↑i)=code (a i,d) := by
  have r := Layer.shift h (clock.take d.val) (part clocked _)
    (fun j => part (flips (a j)) _)
  have e : (clock.take d.val).length=d.val := by
    rw [List.length_take,show clock.length=23 by rfl, Nat.min_eq_left (by omega)]
  rw [e] at r
  funext j
  have z := r.west i (170+j.val) (by omega)
  rw [western,show p+↑d.val-372*↑i-1-↑(170+j.val:Nat)=p+↑d.val-372*↑i-171-↑j.val by omega] at z
  exact z

theorem at_tick {x : Row} {p : Int} {a : Data} (h : mounted x p a) (i t : Nat) :
    seen (frame x t) (p-372*↑i)=code (state (a i) t) := by
  have h' := during (cycle h (t/23)) i ⟨t%23,by omega⟩
  dsimp only at h'
  rw [←run_add,show 23*(t/23)+t%23=t by omega] at h'
  funext j
  have z := congrFun h' j
  simp only [state,seen,frame] at z ⊢
  rw [show p-372*↑i-171-↑j.val+↑t=p+↑(23*(t/23):Nat)+↑(t%23:Nat)-372*↑i-171-↑j.val by omega]
  exact z

def key (v : View) : Nat :=
  (v 2).toNat + 2*((v 3).toNat + 2*((v 4).toNat + 2*((v 5).toNat +
    2*((v 6).toNat + 2*((v 7).toNat + 2*(v 8).toNat)))))

/-- Six bits per key. Values 0 through 22 select bit zero and 23
through 45 select bit one. Keys outside the image default to zero. -/
def table : Nat :=
  0xb009590087800000003c00173408c02c00000000c04407000008401800000000004c0a40580000000ac000014001500000050010000002a00002002800048000000001d1c00220006c040000200a00000c62400e9df00000000024101a02602d

def decode (v : View) : State :=
  let k := (table >>> (6*key v))%64
  (decide (23≤k),⟨k%23,by omega⟩)

theorem decodes (s : State) : decode (code s)=s := by
  rcases s with ⟨b,d⟩
  cases b <;> revert d <;> decide +kernel

instance eqView : DecidableEq View := fun v w =>
  decidable_of_iff (∀ i, v i=w i) funext_iff.symm

def alarm (v : View) : Bool := decide (v ≠ code (decode v))

theorem quiet (s : State) : alarm (code s)=false := by
  simp only [alarm,decodes,ne_eq,not_true,decide_false]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
