import Rule30.LampStopMeterDispatchBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 15000

/-!
One operand of this AND is a previously produced register bit. The
other is a local choice between two equal-width records. Both the
incoming bit and the complete delay survive the conditional charge.
-/

namespace Field.Machine.Finite.Beacon.Charge
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def inlet (b : Bool) := parse (if b then "001" else "100")
def body := parse "00110000"
def word (b : Bool) := inlet b ++ body

def live (b c : Bool) := digits
  (if b then (if c then "20021222120" else "1222")
   else if c then "20212121" else "12202122")

def toll (b c : Bool) := 9+(c && b).toNat

theorem sizes (b : Bool) : width (inlet b)=48 ∧ width body=124 ∧ width (word b)=172 := by
  cases b <;> decide +kernel

open Link in
theorem enter (b c : Bool) : Works (register c) (live b c) (inlet b) 3 := by
  cases b <;> cases c
  · exact e89.follow (e11.follow e37)
  · exact e94.follow (e26.follow e16)
  · exact e16.follow (e37.follow e81)
  exact e26.follow (e17.follow e99)

open Link in
theorem restore (b c : Bool) :
    Works (live b c) (register c) body (6+(c && b).toNat) := by
  cases b <;> cases c
  · exact e4.follow (e25.follow (e48.follow (e47.follow (e11.follow (e37.follow (e4.follow e26))))))
  · exact e37.follow (e4.follow (e94.follow (e94.follow (e26.follow (e16.follow (e37.follow e4))))))
  · exact e6.follow (e25.follow (e48.follow (e47.follow (e11.follow (e37.follow (e4.follow e26))))))
  exact e34.follow (e20.follow (e67.follow (e53.follow (e30.follow (e10.follow (e35.follow e2))))))

theorem action (b c : Bool) : Works (register c) (register c) (word b) (toll b c) := by
  rw [word,toll,show 9+(c && b).toNat=3+(6+(c && b).toNat) by omega]
  exact Works.follow (enter b c) (restore b c)

def job (b : Bool) : Dispatch.Job 172 :=
  ⟨word b,(sizes b).2.2,fun c => ⟨c,toll b c⟩,fun c => action b c⟩

def raw : Nat := 0xf8a3e28f8a3e28f8ba8f8ba8f8a3e28

/-- Auxiliary preimage used only to certify the edited row at age seven. -/
def other (c : Bool) : Nat := raw ^^^ (if c then 0x8ab9e420 else 0x22be0)
def shadow (x : Tape) (n : Nat) (c : Bool) :=
  Rec.concat x n (Rec.concat (other c).testBit 124 (drop x (n+124)))

variable {x s : Tape} {n : Nat} {c b : Bool}

theorem bodyBits (h : drop x n=prefixTape body s) : Window x n 124 raw.testBit := by
  have a : ∀i : Fin 124,prefixTape body empty i=raw.testBit i := by decide +kernel
  intro i l
  change drop x n i=_
  rw [h,early _ _ empty _ l]
  exact a ⟨i,l⟩

theorem east (x : Tape) (n : Nat) (c : Bool) :
    ∀j<n,x j=shadow x n c j := fun _ l => (if_pos l).symm

theorem alternate (x : Tape) (n : Nat) (c : Bool) :
    Window (shadow x n c) n 124 (other c).testBit ∧
    drop (shadow x n c) (n+124)=drop x (n+124) := by
  exact Stage.unpack (Rec.tail _ _ _)

end Field.Machine.Finite.Beacon.Charge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
