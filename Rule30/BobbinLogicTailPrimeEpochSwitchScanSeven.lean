import Rule30.BobbinLogicTailPrimeEpochSwitchScanOutput

/-! A single seven-cell patch supplies an infinite stream of alternating
destinations. All finite prefixes are encodings of the corresponding
conditional programs, with the same exterior. -/

namespace Rule30.WriteChain.Scan.Relay.Seven

set_option maxHeartbeats 5000000

/-- From site -1 westward the seven bits are c,0,1,1,0,1,1. -/
def seed (c : Bool) : Row := fun z =>
  if z= -1 then c else if z≤ -2 then (54:Nat).testBit (-z-2).toNat else false

def wave := ordinary seed 0

def alt (i : Nat) : Bool := decide (i%2=1)

theorem exterior (c : Bool) (z : Int) (h : z< -7 ∨ 0≤z) : seed c z=false := by
  rw [seed,if_neg (by omega)]
  split
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 54<2^6)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rfl

theorem pin (z : Int) (h : z≠ -1) : seed false z=seed true z := by
  simp only [seed,if_neg h]

private theorem start (c : Bool) : Marker.slice (seed c) (-2) 0=(54:Nat).testBit := by
  funext j
  rw [Marker.slice,run,seed,if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

private theorem clock (i : Nat) :
    Marker.grow 54 (i+1) = if i%2=0 then 50 else 55 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Marker.grow,ih]
    by_cases h : i%2=0
    · rw [if_pos h,if_neg (by omega)]
      rfl
    rw [if_neg h,if_pos (by omega)]
    rfl

private theorem observation (c : Bool) (i : Nat) :
    let u := (Marker.grow 54 i).testBit
    word wave c 1 0 i=(u 0,u 1 ^^ u 0) := by
  have h := Marker.physical (seed c) (-2) i
  rw [start,Marker.packed] at h
  dsimp only
  rw [←h,word,cell,wave,ordinary,ordinary,Nat.zero_add,Marker.slice,Marker.slice]
  rw [show (0:Int)+↑i-↑(1+2*i+1:Nat)= -2-↑i-↑(0:Nat) by omega,
    show (0:Int)+↑i-↑(1+2*i+2:Nat)= -2-↑i-↑(1:Nat) by omega]

theorem programFromSeed (c : Bool) : word wave c 1 0=program false true alt := by
  funext i
  rw [observation]
  match i with
  | 0 | 1 | 2 => rfl
  | j+3 =>
    rw [program,clock]
    by_cases h : j%2=0
    · rw [if_pos (by omega)]
      have a : alt j=false := by simp [alt,h]
      have b : alt (j+1)=true := by simp [alt,show (j+1)%2=1 by omega]
      rw [a,b]
      rfl
    rw [if_neg (by omega)]
    have a : alt j=true := by simp [alt,show j%2=1 by omega]
    have b : alt (j+1)=false := by simp [alt,show (j+1)%2=0 by omega]
    rw [a,b]
    rfl

/-- Every prefix of the infinite program reads back from exactly
the same two seven-cell seeds. -/
theorem sameSeed (n : Nat) : strip (program false true alt) n (seed false)=seed := by
  let v := program false true alt
  funext c z
  have h : Agree n (rowWord (device v n (seed false)) c 1 0) (rowWord wave c 1 0) := by
    have e := loaded v n (seed false) c
    rw [←flatten (w:=wave) (follows _ _),programFromSeed]
    exact e
  by_cases hi : 0≤z
  · exact ((outside v n (seed false) c).1 _ hi).trans (exterior c z (Or.inr hi)).symm
  by_cases hz : z= -1
  · subst z
    rfl
  by_cases lo : z < -(1+2*↑n)
  · rw [(outside _ n _ _).2 z lo]
    cases c
    · rfl
    exact pin z hz
  let i := (-z-2).toNat/2
  have e := congrArg get (h i (by unfold i;omega))
  rw [rawPair,rawPair,device,wave,ordinary,ordinary,ordinary,ordinary,run,run] at e
  by_cases q : z=(0:Int)+↑(0:Nat)-↑(1+2*i+2:Nat)
  · rw [q]
    exact congrArg Prod.fst e
  rw [show z=(0:Int)+↑(0:Nat)-↑(1+2*i+1:Nat) by unfold i at *;omega]
  exact congrArg Prod.snd e

end Rule30.WriteChain.Scan.Relay.Seven
