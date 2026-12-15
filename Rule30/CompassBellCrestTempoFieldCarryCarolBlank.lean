import Rule30.CompassBellCrestTempoFieldCarryCarolReader

/-! A literal singleton zero job is already present in the untouched Canal medium. Its appendant table is the same 0110. Its complete empty-tape parse occurs six ticks later. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Canal.Chime (shape flag program)
open Canal.Compare (slab)

def zeroSeed : Nat := 0x6ec367964b51329c
def quiet (j : Nat) := lay (place j) 0 zeroSeed

variable (j : Nat)

theorem quietTop : Fast.Top (quiet j) (place j+1) zeroSeed := Canal.upper _ _ _
theorem quietWest : Lower (quiet j) (place j) 0 := Canal.lower _ _ _

def miss : Clock where
  x := quiet j
  d := place j+61
  P := 2
  E := Binary.age 0 [false]
  B n := Canal.witness (place j) (place j+61) (2^(1+n))
  H := by
    have u := (quietTop j).returns (k:=60) (P:=2) (by decide +kernel)
    rwa [show place j+1+↑(60:Nat)=place j+61 by omega] at u
  L := by
    intro n
    have p := (quietWest j).changed (place j+61) (1+n)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loadMiss : Binary.Loaded (miss j) program := by
  have a : (List.ofFn fun i : Fin (Fast.raw program).length =>
      zeroSeed.testBit (60+i.val))=Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←quietTop j]
  change quiet j (place j+61+↑i.val)=_
  congr 1;omega

theorem tapMiss : (miss j).tap 1=place j+57 ∧ quiet j ((miss j).tap 1)=false := by
  have a := (miss j).locate ((quietTop j).higher 56) 1 (by rw [show (miss j).P=2 from rfl];decide +kernel)
  rw [a,quietTop]
  exact ⟨by omega,by decide⟩

theorem medium : West (lay (place j) 0 slab) base (place j+533) := by
  intro i l
  by_cases q : i≤place j
  · obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j-↑k := ⟨(place j-i).toNat,by omega⟩
    rw [Canal.lower,place,periodic]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j+1+↑k := ⟨(i-place j-1).toNat,by omega⟩
  rw [Canal.upper,base,show ((place j+1+↑k-1)%533).toNat=k by unfold place site origin at *;omega]

theorem copyZero : West (quiet j) (lay (place j) 0 slab) (place j+64) := by
  intro i l
  by_cases q : i≤place j
  · obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j-↑k := ⟨(place j-i).toNat,by omega⟩
    rw [quiet,Canal.lower,Canal.lower]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j+1+↑k := ⟨(i-place j-1).toNat,by omega⟩
  rw [quiet,Canal.upper,Canal.upper,show zeroSeed=slab%2^64 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true (show k<64 by omega),Bool.true_and]

theorem shortZero :
    West ((miss j).row 3) (Ruler.frame (lay (place j) 0 slab) 6) (place j+61) := by
  intro i l
  by_cases q : i≤place j
  · exact ((copyZero j).move 6) (i+6) (by omega)
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=place j+1+↑k := ⟨(i-place j-1).toNat,by omega⟩
  change Ruler.frame (quiet j) 6 (place j+1+↑k)=_
  have a : Fast.Top (lay (place j) 0 slab) (place j+1) slab := Canal.upper _ _ _
  rw [(quietTop j).run,a.run]
  have p : (Ray.walk zeroSeed 6)%2^61=(Ray.walk slab 6)%2^61 := by decide +kernel
  have g := congrArg (fun z : Nat => z.testBit k) p
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : k<61),Bool.true_and] using g

end Rule30.ForwardLoom.Carol
