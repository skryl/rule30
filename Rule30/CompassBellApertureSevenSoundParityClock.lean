import Rule30.CompassBellApertureSevenSoundParityView

/-! A common calibration for a fixed number of visits. The
only two possible final ranks differ by exactly one tap period.
The marked appendant gives the pulse time to arrive. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal.Latch
open Flare
open Frame (factorP)

def program := Envelope.extend Parity.goal
def ref := Focus.Path.seed program
def period := ref.P*factorP
def site (k : Nat) := 3*k+1
def radius : Int := ↑(Fast.raw program).length+2
def upper (k : Nat) := 8*2^(3*k)

theorem pace : period=2^11*6929 := by
  have g : ref.P=2^11 := (Focus.power (Fast.raw program)).trans rfl
  rw [period,g,Frame.factorEq]

theorem rates (k : Nat) :
    rank k true=7*2^(3*k) ∧ rank k false=5*2^(3*k) := by
  rw [rank,rank,formula,formula,Nat.mul_comm 7,Nat.mul_comm 5]
  exact ⟨rfl,rfl⟩

def turn (c : Fast.Clock) (j n : Nat) :=
  if c.row n (c.tap j) then 0 else 2^j

theorem high (c : Fast.Clock) (j n : Nat) :
    c.row (turn c j n+n) (c.tap j)=true := by
  rw [turn]
  split
  · rw [Nat.zero_add];assumption
  rename_i h
  rw [Nat.add_comm,Bool.eq_not_of_ne (c.front n j).1,Bool.eq_false_iff.mpr h]
  rfl

theorem low (c : Fast.Clock) (j n m : Nat) (h : m%2=1) :
    c.row (turn c j (n+2^j*m)+n) (c.tap j)=false := by
  have z := high c j (n+2^j*m)
  rw [←Nat.add_assoc,c.stride,h] at z
  simpa using z

def phase (k : Nat) := turn ref (site k) (factorP*rank k true)
def basis (k : Nat) : Shell.Choice where
  ref := Focus.age ref (phase k)
  k := site k
  order := Focus.orderOf (Fast.raw program)
  power := Focus.power (Fast.raw program)

theorem selected (k : Nat) (b : Bool) :
    let c := (basis k).ref
    c.row (factorP*rank k b) (c.tap (site k))=b := by
  dsimp only [basis]
  rw [Focus.aged,Focus.location]
  cases b
  · have h : factorP*rank k true=factorP*rank k false+2^site k*factorP := by
      have e : rank k true=rank k false+2^site k := by
        rw [(rates k).1,(rates k).2,site,Nat.pow_succ]
        omega
      rw [e,Nat.mul_add,Nat.mul_comm _ (2^site k)]
    rw [phase,h]
    exact low _ _ _ _ (by rw [Frame.factorEq])
  exact high ..

theorem loadedRef (k : Nat) : (basis k).ref.Loaded program :=
  Focus.agedLoaded _ _ (Focus.literal program)

private theorem agedRoom (q : Fast.Clock) (r : Int) (h : Focus.origin q r) (u : Nat) :
    Focus.origin (Focus.age q u) r :=
  ⟨h.1,fun i l => Focus.blank q r h (q.P*u) i l⟩

theorem room (k : Nat) : Focus.origin (basis k).ref radius :=
  agedRoom (Focus.rawOrigin (Fast.raw program)) _ (Focus.room _) (phase k)

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
