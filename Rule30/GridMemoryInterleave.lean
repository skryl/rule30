import Rule30.GridMemoryArrival

/-!
Two independent literal input words. Place switches on even
addresses and data on odd ones, without preprocessing either word.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Head (differs)
open Transit.Integrals (cube)

def mix (x y : Digits) : Digits := fun i =>
  if i%2=1 then x (i/2) else y (i/2)

theorem odd (x y : Digits) (i : Nat) : mix x y (2*i+1)=x i := by
  simp [mix,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]

theorem even (x y : Digits) (i : Nat) : mix x y (2*i)=y i := by
  simp [mix,show (2*i)%2=0 by omega,show (2*i)/2=i by omega]

theorem first {x z : Digits} {i : Nat} (h : differs x z i) (y : Digits) :
    differs (mix x y) (mix z y) (2*i+1) := by
  constructor
  · rw [odd,odd]
    exact h.1
  intro j l
  unfold mix
  split
  · exact h.2 _ (by omega)
  rfl

theorem toggle (x y : Digits) (i : Nat) :
    Transit.Integrals.flip (mix x y) (2*i)=mix x (Transit.Integrals.flip y i) := by
  funext j
  by_cases e : j=2*i
  · rw [e,even,Transit.Integrals.flip,even,Transit.Integrals.flip,if_pos rfl,if_pos rfl]
  rw [Transit.Integrals.flip,if_neg e,mix,mix]
  split
  · rfl
  rw [Transit.Integrals.flip,if_neg (by omega)]

/-- All other switches, including the one immediately preceding
the differing digit, are held fixed in the two experiments. -/
def Allowed (y v : Digits) (i n : Nat) :=
  ∀ j,j≤i ∨ n<j → v j=y j

theorem congr {f g : Digits → Bool} {x z y : Digits} {i r : Nat}
    (h : ∀ v, Allowed y v i (i+r) → f (mix x v)=g (mix z v)) :
    cube (2*i+1) r f (mix x y)=cube (2*i+1) r g (mix z y) := by
  induction r generalizing f g with
  | zero => exact h y (fun _ _ => rfl)
  | succ r ih =>
    rw [cube,cube]
    apply ih
    intro v hv
    have a : Allowed y v i (i+(r+1)) := fun j l => hv j (by omega)
    have b : Allowed y (Transit.Integrals.flip v (i+r+1)) i (i+(r+1)) := by
      intro j l
      rw [Transit.Integrals.flip,if_neg (by omega),hv _ (by omega)]
    rw [show 2*i+1+2*r+1=2*(i+r+1) by omega,toggle,toggle,h v a,h _ b]

theorem separates {f : Digits → Bool} {x z y : Digits} {i r : Nat}
    (h : (cube (2*i+1) r f (mix x y) ^^ cube (2*i+1) r f (mix z y))=true) :
    ∃ v, Allowed y v i (i+r) ∧ f (mix x v)≠f (mix z v) := by
  apply Classical.byContradiction
  intro no
  have e : ∀ v, Allowed y v i (i+r) → f (mix x v)=f (mix z v) :=
    fun v h => Classical.byContradiction fun g => no ⟨v,h,g⟩
  rw [congr e,Bool.xor_self] at h
  cases h

end Rule30.Grid.Interleaved
