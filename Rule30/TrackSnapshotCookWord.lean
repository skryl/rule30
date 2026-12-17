import Rule30.CookReturn

/-! The two literal Rule 110 markers from §1 of Cook's “A Concrete View
of Rule 110 Computation”, interpreted as raw words in Rule 30. The
kernel checks a packed single-one orbit, with the sampling directions
given by Cook.Marker. -/
namespace Rule30.TrackSnapshotCook
open Cook (Marker)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def spatial : Marker := ⟨.space,
  [false,true,true,false,true,false,false,true,true,false,true,false,false,false], by decide⟩

def temporal : Marker := ⟨.time,
  [true,true,false,true,false,true,false,true,false,true,true,true,true,true,true], by decide⟩

def single : Row := fun i => decide (i=0)

/-- The east-moving ray at site -d+t is bit zero. Only rays at and
to its east can influence it, so the finite shift loses no data there. -/
def rays (d : Nat) : Nat → Nat
  | 0 => 2^d
  | t+1 =>
    let u := rays d t
    u ^^^ ((u >>> 1) ||| (u >>> 2))

theorem ray (d t i : Nat) :
    (rays d t).testBit i=run single t (-↑d+↑t+↑i) := by
  induction t generalizing i with
  | zero =>
    rw [rays,Nat.testBit_two_pow,run,single]
    exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    simp only [rays,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,ih,run,step,localRule]
    rw [show -(d:Int)+↑(t+1:Nat)+↑i-1= -↑d+↑t+↑i by omega,
      show -(d:Int)+↑(t+1:Nat)+↑i= -↑d+↑t+↑(1+i:Nat) by omega,
      show -(d:Int)+↑t+↑(1+i:Nat)+1= -↑d+↑t+↑(2+i:Nat) by omega]

/-- Left to right: 01101001101000. -/
theorem row : spatial.present single 73 11 := by
  have a : ∀k : Fin spatial.word.length,
      (rays 213 73).testBit (151+k.val)=spatial.word.get k := by decide +kernel
  intro k
  have e := a k
  rw [ray,show -(↑(213:Nat):Int)+↑(73:Nat)+↑(151+k.val:Nat)=11+↑k.val by omega] at e
  exact e

/-- Oldest to newest at the same site: 110101010111111. -/
theorem column : temporal.present single 199 90 := by
  have a : ∀k : Fin temporal.word.length,
      (rays 213 (199+k.val)).testBit (104-k.val)=temporal.word.get k := by decide +kernel
  intro k
  have e := a k
  have z : k.val<15 := k.isLt
  rw [ray,show -(↑(213:Nat):Int)+↑(199+k.val:Nat)+↑(104-k.val:Nat)=90 by omega] at e
  exact e

end Rule30.TrackSnapshotCook
