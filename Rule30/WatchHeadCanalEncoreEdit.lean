import Rule30.WatchHeadCanalEncore

/-! Synchronized diagnostic replacement of the four data taps carrying
the newly generated copy. The unedited input uses the same evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Watched.Control.Motion.Vault (Ray.walk)
open Chime (Input key)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 80000
set_option Elab.async false

private theorem replaceBit {n t : Nat} {x : Row} {z : Nat}
    (h : bed.Segment n t x z) (j : Nat) (b : Bool) :
    bed.Segment n t (trial x (root n+↑j+↑t) b) (Chime.put z (51236+j) b) := by
  have p : x (root n+↑j+↑t)=z.testBit (51236+j) := by
    have q := h.2 (51236+j)
    rw [show bed.start n+↑t+↑(51236+j:Nat)=root n+↑j+↑t by
      unfold root Release.root
      have : bed.T=25618 := rfl
      omega] at q
    exact q
  rw [Chime.put]
  split
  · rename_i e
    rw [←e,←p,identity]
    exact h
  rename_i e
  have q := h.changed j
  unfold root at p
  rw [flip,p,Bool.eq_not_of_ne e,Bool.not_not] at q
  exact q

variable (n : Nat) (m u : Bool) (w : Input)

def loc (j : Nat) := root n+↑j+↑(5774:Nat)
def pins (x : Row) := (x (loc n 16),x (loc n 15),x (loc n 13),x (loc n 11))
def revised :=
  trial (trial (trial (trial (run (place n m u) 5774) (loc n 16) w.1)
    (loc n 15) w.2.1) (loc n 13) w.2.2.1) (loc n 11) w.2.2.2
def history := Chime.splice (place n m u) 5774 (revised n m u w)
def changed :=
  Chime.put (Chime.put (Chime.put (Chime.put (Ray.walk (whole m u) 5774)
    (51236+16) w.1) (51236+15) w.2.1) (51236+13) w.2.2.1) (51236+11) w.2.2.2

theorem literal : pins n (revised n m u w)=w := by
  simp only [pins,revised,trial,if_pos rfl]
  simp [loc]

theorem untouched (i : Int) (a : i≠loc n 16) (b : i≠loc n 15)
    (c : i≠loc n 13) (d : i≠loc n 11) :
    revised n m u w i=run (place n m u) 5774 i := by
  simp [revised,trial,a,b,c,d]

theorem altered :
    bed.Segment n bed.T (run (revised n m u w) 19844) (Ray.walk (changed m u w) 19844) := by
  have h := (start n m u).after 5774
  exact (replaceBit (replaceBit (replaceBit (replaceBit h 16 w.1)
    15 w.2.1) 13 w.2.2.1) 11 w.2.2.2).after 19844

def solidOn : Nat := wireTop% initial 51236 0x1a9c85b13c8
theorem solidOn_eq : solidOn=whole false true := by decide +kernel
canalWalk solidOnAt solidOn 5774 1024
def solidOnCopy : Nat := wireTop% solidOnAt 51236 0x1a85d6aa487
theorem solidOnCopy_eq : Ray.walk (whole false true) 5774=solidOnCopy := by
  rw [←solidOn_eq,solidOnAt_certified]
  decide +kernel

def solidOff : Nat := wireTop% initial 51236 0x1a9485b13c8
theorem solidOff_eq : solidOff=whole false false := by decide +kernel
canalWalk solidOffAt solidOff 5774 1024
def solidOffCopy : Nat := wireTop% solidOffAt 51236 0x1a8dac0ffee
theorem solidOffCopy_eq : Ray.walk (whole false false) 5774=solidOffCopy := by
  rw [←solidOff_eq,solidOffAt_certified]
  decide +kernel

def missOn : Nat := wireTop% initial 51236 0x1a9db967144
theorem missOn_eq : missOn=whole true true := by decide +kernel
canalWalk missOnAt missOn 5774 1024
def missOnCopy : Nat := wireTop% missOnAt 51236 0x1a844c0b5e2
theorem missOnCopy_eq : Ray.walk (whole true true) 5774=missOnCopy := by
  rw [←missOn_eq,missOnAt_certified]
  decide +kernel

def missOff : Nat := wireTop% initial 51236 0x1a95b967144
theorem missOff_eq : missOff=whole true false := by decide +kernel
canalWalk missOffAt missOff 5774 1024
def missOffCopy : Nat := wireTop% missOffAt 51236 0x1a8c34c8528
theorem missOffCopy_eq : Ray.walk (whole true false) 5774=missOffCopy := by
  rw [←missOff_eq,missOffAt_certified]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
