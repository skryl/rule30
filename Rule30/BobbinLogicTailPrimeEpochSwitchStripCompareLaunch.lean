import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimerGate
import Rule30.BobbinLogicTailPrimeEpochSwitchMarker

/-! A finite patch and fixed period-24 western exterior. The target
of the recurring comparison gate now launches a west-going sequence
of writes. Only the original program pin differs between the rows. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

def state (s : Bool) : State := ⟨s,true,false,false⟩

def wind (j : Nat) : Bool := (0x4ab0ef:Nat).testBit (j%24)

def seed (s : Bool) : Row := fun z =>
  if z< -108 then wind (-109-z).toNat else
  if z< -1 then (0x48f25e1ac6c3c95b6a38e855e06:Nat).testBit (-2-z).toNat
  else atBit (state s).word (z+1).toNat

theorem loaded (s : Bool) : installed (seed s) 0 (state s) := by
  intro j
  rw [seed,if_neg (by omega),if_neg (by omega),show ((0:Int)-1+↑j+1).toNat=j by omega]

theorem west (s : Bool) (z : Int) (l : z< -108) :
    seed s z=wind (-109-z).toNat := by rw [seed,if_pos l]

theorem east (s : Bool) (z : Int) (l : 20≤z) : seed s z=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),empty_above _ (by rw [State.length];omega)]

theorem pin (z : Int) (h : z≠0) : seed false z=seed true z := by
  by_cases a : z< -1
  · rw [seed,seed,if_pos a,if_pos a]
  have g := loaded false (z+1).toNat
  have p := loaded true (z+1).toNat
  rw [show (0:Int)-1+↑(z+1).toNat=z by omega] at g p
  rw [g,p]
  by_cases b : z= -1
  · subst z;rfl
  rw [show (z+1).toNat=(z-1).toNat+2 by omega]
  rfl

def observation (s : Bool) (t : Nat) := Marker.slice (seed s) 33 t

private def cap (s : Bool) : Nat :=
  if s then 0x2ac3bd2ac3bd2ac3bd2ac3be4792f0d6361e4adb51c742af03384784000
       else 0x2ac3bd2ac3bd2ac3bd2ac3be4792f0d6361e4adb51c742af03184784000

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem covers : ∀s : Bool,∀j : Fin 236,
    observation s 0 j.val=(cap s).testBit j.val := by decide +kernel

private theorem checked : ∀s : Bool,
    (Marker.grow (cap s) 35)%2^166=(if s then 401 else 400) := by decide +kernel

private theorem clear : ∀s : Bool,∀j : Fin 18,
    (Marker.grow (cap s) (17+j.val)).testBit 1=false := by decide +kernel

private theorem fast (s : Bool) (t j : Nat) (l : 2*t+j<236) :
    observation s t j=(Marker.grow (cap s) t).testBit j := by
  rw [observation,Marker.physical,←Marker.packed]
  exact Marker.cone (fun a h => covers s ⟨a,h⟩) t j l

theorem corridor (s : Bool) (n : Nat) (l : n<18) :
    observation s (17+n) 1=false := by
  rw [fast _ _ _ (by omega)]
  exact clear s ⟨n,l⟩

theorem near (s : Bool) (j : Nat) (h : j<166) :
    observation s 35 j=(if s then 401 else 400 : Nat).testBit j := by
  rw [fast _ _ _ (by omega),←checked s,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]

theorem periodic (s : Bool) (t j k : Nat) (a : 142≤j) (b : 142≤k)
    (l : j%24=k%24) : observation s t j=observation s t k := by
  induction t generalizing j k with
  | zero =>
    simp only [observation,Marker.slice,Rule30.run]
    rw [west s _ (by omega),west s _ (by omega),wind,wind]
    congr 1
    omega
  | succ t ih =>
    have g : observation s (t+1)=Marker.shift (observation s t) := Marker.recur _ _ _
    simp only [g,Marker.shift]
    rw [ih (j+2) (k+2) (by omega) (by omega) (by omega),
      ih (j+1) (k+1) (by omega) (by omega) (by omega),ih j k a b l]

theorem joined (s : Bool) :
    observation s 35=(if s then 401 else 400 : Nat).testBit := by
  funext j
  by_cases h : j<166
  · exact near s j h
  let k := 142+(j-142)%24
  have f (r : Nat) (l : 142≤r) :
      (if s then 401 else 400 : Nat).testBit r=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (if s then 401 else 400 : Nat)<2^9
      from by cases s <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [periodic s 35 j k (by omega) (by unfold k;omega) (by unfold k;omega),
    near _ _ (by unfold k;omega),f _ (by unfold k;omega),f _ (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch
