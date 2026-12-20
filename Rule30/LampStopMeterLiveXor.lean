import Rule30.LampStopMeterLiveBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000

/-!
A choice between passing and toggling a register, with the same
delay in both modes for both possible incoming states.
-/

namespace Field.Machine.Finite.Beacon.Parity
open Fifteen Branch Pick Short Twin Stage Growth
open Dispatch

def path (a : Bool) := parse (if a then "01000001011101110100010" else "10101101000010101101000")

open Link in
theorem swap (a c : Bool) : Works (register c) (register (c ^^ a)) (path a) 22 := by
  cases a <;> cases c
  · exact e89.follow (e11.follow (e62.follow (e80.follow (e52.follow (e47.follow (e11.follow (e62.follow
      (e34.follow (e19.follow (e39.follow (e6.follow (e95.follow (e27.follow (e50.follow (e12.follow
      (e63.follow (e59.follow (e41.follow (e57.follow (e35.follow (e2.follow e26)))))))))))))))))))))
  · exact e95.follow (e27.follow (e50.follow (e12.follow (e63.follow (e59.follow (e41.follow (e57.follow
      (e35.follow (e2.follow (e26.follow (e17.follow (e99.follow (e80.follow (e91.follow (e73.follow
      (e103.follow (e98.follow (e78.follow (e88.follow (e75.follow (e37.follow e4)))))))))))))))))))))
  · exact e17.follow (e99.follow (e34.follow (e19.follow (e39.follow (e7.follow (e28.follow (e51.follow
      (e13.follow (e64.follow (e60.follow (e68.follow (e71.follow (e52.follow (e82.follow (e47.follow
      (e11.follow (e62.follow (e34.follow (e19.follow (e39.follow (e44.follow e6)))))))))))))))))))))
  · exact e26.follow (e89.follow (e11.follow (e37.follow (e4.follow (e26.follow (e17.follow (e99.follow
      (e80.follow (e92.follow (e86.follow (e83.follow (e13.follow (e64.follow (e60.follow (e105.follow
      (e70.follow (e46.follow (e10.follow (e35.follow (e2.follow (e94.follow e26)))))))))))))))))))))

def toggle (a : Bits) : Dispatch.Program 382 := fun k =>
  ⟨path (a k),by cases a k <;> rfl,fun c => ⟨c ^^ a k,22⟩,fun c => swap _ c⟩

def script (a b : Bits) : Dispatch.Program 554 := bundle (toggle a) b (fun _ => Dispatch.idle)
def load (p q a b : Bits) := Dispatch.board (script a b) p q
def port (k : Nat) := 192+706*k

theorem four (p q a b : Bits) (k : Nat) :
    load p q a b (↑(port k)+470)=p k ∧ load p q a b (↑(port k)+465)=q k ∧
    load p q a b (↑(port k)+372)=a k ∧ load p q a b (↑(port k)-10)=b k := by
  obtain ⟨s,t⟩ := pinsAt (script a b) p q k
  rw [show (↑(Dispatch.edge 554 (k+1)):Int)-64=↑(port k)+470 by unfold Dispatch.edge port;omega] at s
  rw [show (↑(Dispatch.edge 554 (k+1)):Int)-69=↑(port k)+465 by unfold Dispatch.edge port;omega] at t
  refine ⟨s,t,?_⟩
  rw [load,Dispatch.board,show (↑(port k):Int)+372=↑(Dispatch.edge 554 k)+1+↑(543:Nat) by unfold port Dispatch.edge;omega,
    show (↑(port k):Int)-10=↑(Dispatch.edge 554 k)+1+↑(161:Nat) by unfold port Dispatch.edge;omega,
    Dispatch.slot _ _ _ _ (by decide),Dispatch.slot _ _ _ _ (by decide)]
  change prefixTape (path (a k)++(Charge.word (b k)++[])) empty 10=a k ∧
    prefixTape (path (a k)++(Charge.word (b k)++[])) empty 392=b k
  cases a k <;> cases b k <;> decide +kernel

def bit (a : Bits) (k : Nat) : Nat → Bool
  | 0 => true
  | d+1 => bit a (k+1) d ^^ a k

def total (a b : Bits) (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => total a b (k+1) d+(bit a k (d+1) && b k).toNat

theorem bounded (a b : Bits) (k d : Nat) : total a b k d≤d := by
  induction d generalizing k with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    rw [total]
    have t := ih (k+1)
    cases bit a k (d+1) <;> cases b k <;> simp <;> omega

def ones (a : Bits) (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => ones a (k+1) d+(a k).toNat

theorem even (a : Bits) (k d : Nat) :
    bit a k d=decide (ones a k d%2=0) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [bit,ih,ones]
    cases a k
    · simp
    · by_cases h : ones a (k+1) d%2=0
      · rw [decide_eq_true h,decide_eq_false (by simp;omega)]
        rfl
      rw [decide_eq_false h,decide_eq_true (by simp;omega)]
      rfl

end Field.Machine.Finite.Beacon.Parity
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
