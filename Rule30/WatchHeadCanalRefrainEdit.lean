import Rule30.WatchHeadCanalRefrain

/-! Synchronized diagnostic replacement of the four data taps carrying
the newly generated copy. The unedited input uses the same evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Watched.Control.Motion.Vault (Ray.walk)
open Chime (Input key)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 80000
set_option Elab.async false

private theorem replaceBit {n t : Nat} {x : Row} {z : Nat}
    (h : bed.Segment n t x z) (j : Nat) (b : Bool) :
    bed.Segment n t (trial x (root n+↑j+↑t) b) (Chime.put z (24152+j) b) := by
  have p : x (root n+↑j+↑t)=z.testBit (24152+j) := by
    have q := h.2 (24152+j)
    rw [show bed.start n+↑t+↑(24152+j:Nat)=root n+↑j+↑t by
      unfold root Release.root
      have : bed.T=12076 := rfl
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

variable (n : Nat) (w : Input)

def loc (j : Nat) := root n+↑j+↑(2878:Nat)
def pins (x : Row) := (x (loc n 23),x (loc n 16),x (loc n 15),x (loc n 12))
def revised :=
  trial (trial (trial (trial (run (place n true) 2878) (loc n 23) w.1)
    (loc n 16) w.2.1) (loc n 15) w.2.2.1) (loc n 12) w.2.2.2
def history := Chime.splice (place n true) 2878 (revised n w)
def changed :=
  Chime.put (Chime.put (Chime.put (Chime.put (Ray.walk (whole true) 2878)
    (24152+23) w.1) (24152+16) w.2.1) (24152+15) w.2.2.1) (24152+12) w.2.2.2

theorem literal : pins n (revised n w)=w := by
  simp only [pins,revised,trial,if_pos rfl]
  simp [loc]

theorem untouched (i : Int) (a : i≠loc n 23) (b : i≠loc n 16)
    (c : i≠loc n 15) (d : i≠loc n 12) :
    revised n w i=run (place n true) 2878 i := by
  simp [revised,trial,a,b,c,d]

theorem altered :
    bed.Segment n bed.T (run (revised n w) 9198) (Ray.walk (changed w) 9198) := by
  have h := (start n true).after 2878
  exact (replaceBit (replaceBit (replaceBit (replaceBit h 23 w.1)
    16 w.2.1) 15 w.2.2.1) 12 w.2.2.2).after 9198

def origin : Nat := wireTop% initial 24152 0x1af871ea6a1
theorem origin_eq : origin=whole true := by decide +kernel
canalWalk beforeCopy origin 2878 1024
def copyWord : Nat := wireTop% beforeCopy 24152 0x1adfa65c199
theorem copy_eq : Ray.walk (whole true) 2878=copyWord := by
  rw [←origin_eq,beforeCopy_certified]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
