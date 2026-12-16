import Rule30.ForwardLoomBraidTwin110Gate

/-! All four two-output modes, both last input commands, and both
assignments of the last cell for every eastern continuation. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing (Op)
open Packet (evolve agree)
open Plan.Packed (join)
open Chain110 (rewrite)
open Trio (laneRun flat free reflect after append broadcast choices)

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def guardCheck (q : Nat) : Bool := agree (1024*10)
  (laneRun 1024 (join 1024 28 (flat 1024 q 28) (free 1024 10)) 14)
  (flat 1024 (evolve q 14) 10)

theorem guarded {q : Nat} (h : guardCheck q=true) (a : Fin 1) (b : Fin 1024) :
    (Op.mk 19 28 q 14).guard a.val b.val=true := by
  have u : agree 10 (evolve (join 1 28 q b.val) 14) (evolve q 14)=true :=
    reflect b.isLt (after (append b.isLt (broadcast b.isLt) (choices b.isLt (k:=10))) 14) h
  have z (v : Nat) : join 1 0 a.val v=v := by simp [join,Rule30.Plan.Packed.ones]
  change agree 10 (evolve (join 1 0 a.val (join 1 28 q b.val)) 14)
    (evolve (join 1 0 a.val q) 14)=true
  rwa [z,z]

theorem safeLast (m : Mode) (c : Bool) : (last m c).Safe := by
  have h : ∀u v s : Bool,guardCheck ((Mode.mk u v).bits s)=true :=
    by decide +kernel
  exact ⟨by change 14≤19;decide,by change 28≤28;decide,guarded (h m.merge m.invert c)⟩

theorem lastTable : ∀u v a b c : Bool,∀z : Fin 128,
    let m := Mode.mk u v
    let r := evolve (join 1 28 (last m c).bits (join 1 15 (Chain110.latch a b) z.val)) 7
    r.testBit 25=c ∧ ∀w : Bool,
      agree 12 (evolve (rewrite r 25 w) 12) (stored (turn m (a,b) w))=true := by
  decide +kernel

end Rule30.ForwardLoom.Braid.Twin110
