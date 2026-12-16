import Rule30.PentaTollEyeLatchBoard

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

variable {q b : Bool} {x y : Row}

theorem observed (h : Packet.Has x 0 8 (word q b)) :
    x 4=b ∧ x 5=q := by
  have a : x 4=(word q b).testBit 4 := (h 4 (by decide)).symm
  have d : x 5=(word q b).testBit 5 := (h 5 (by decide)).symm
  rw [a,d];cases q <;> cases b <;> decide +kernel

theorem agree (a : Packet.Has x (-146) 312 plateWord)
    (d : Packet.Has y (-146) 312 plateWord) :
    ∀i : Int, 133≤i → i<166 → x i=y i := by
  intro i l r
  have h : (i+146).toNat<312 := by omega
  have z := (a _ h).symm.trans (d _ h)
  rwa [show (-146:Int)+↑(i+146).toNat=i by omega] at z

def pairAt (x : Row) (k : Nat) := (run x k 5, run x k 4)

theorem onPair (a : Packet.Has x 0 8 (word q b)) : (x 5,x 4)=(q,b) :=
  by rw [(observed a).2,(observed a).1]

theorem pairResult (h : Signals x q b) :
    pairAt x 69537=(q,b) ∧ pairAt x 139074=(q ^^ b,q) :=
  ⟨onPair (x:=run x 69537) h.half,onPair (x:=run x 139074) h.result⟩

end Rule30.Penta.Toll.EyeLatch
