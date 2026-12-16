import Rule30.ForwardLoomBraidPulse110Finite

/-! A live fourth wire for the Pulse110 break. The command pair
is the same on every lap. Guard checks pack 256 eastern choices
at a time and quantify over the remaining high bits separately. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Routing (Op)
open Packet (agree evolve)
open Plan.Packed (join join_left join_right bit)
open Trio (laneRun flat free reflect after append broadcast choices)

def send : Op := ⟨17,26,58916353,13⟩
def receive : Op := ⟨22,31,1048514347,18⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

theorem split256 (n : Nat) : join 1 8 (n%256) (n/256)=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (join 1 8 (n%2^8) (n/2^8)).testBit i=n.testBit i
  by_cases h : i<8
  · have g := join_left (L:=1) (x:=n%2^8) (y:=n/2^8) (j:=0) (by decide) h
    simpa only [bit,Nat.one_mul,Nat.add_zero,Nat.testBit_mod_two_pow,h,
      decide_true,Bool.true_and] using g
  have g := join_right (L:=1) (x:=n%2^8) (y:=n/2^8) (j:=0)
    (i:=i) (n:=8) (by omega)
  rw [←Nat.shiftRight_eq_div_pow] at g ⊢
  simpa [bit,Nat.testBit_shiftRight,show 8+(i-8)=i by omega] using g

def tailBlock (k b : Nat) := join 256 8 (free 256 8) (flat 256 b k)

theorem block (k n : Nat) :
    Trio.Match 256 (tailBlock k (n/256)) (n%256) n (8+k) := by
  have h : n%256<256 := by omega
  have g := append h (choices h (k:=8)) (broadcast h (n:=k) (x:=n/256))
  rw [split256] at g
  exact g

theorem safeSend : send.Safe := by
  have h : ∀i : Fin 1,∀j : Fin 256,send.guard i.val j.val=true := by decide +kernel
  exact ⟨by decide,by decide,h⟩

def check (a b : Nat) := agree (256*13)
  (laneRun 256 (join 256 5 (flat 256 a 5)
    (join 256 31 (flat 256 receive.bits 31) (tailBlock 5 b))) 18)
  (flat 256 (evolve (join 1 5 a receive.bits) 18) 13)

theorem checked : ∀a b : Fin 32,check a.val b.val=true := by decide +kernel

theorem safeReceive : receive.Safe := by
  refine ⟨by decide,by decide,?_⟩
  intro i j
  change Fin 32 at i
  change Fin 8192 at j
  have h : j.val%256<256 := by omega
  exact reflect h (after (append h (broadcast h (n:=5) (x:=i.val))
    (append h (broadcast h (n:=31) (x:=receive.bits)) (block 5 j.val))) 18)
    (checked i ⟨j.val/256,by omega⟩)

end Rule30.ForwardLoom.Braid.Bell110
