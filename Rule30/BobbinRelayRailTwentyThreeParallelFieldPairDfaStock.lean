import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The initialization shifts the exterior by a known phase for every finite script. A neutral twenty-ray periodic background can therefore be shared by scripts with different tables and lengths.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

open Write.Mixed (Clean)

variable {k : Nat}

theorem clean (f : Map) (g : Clean s n k) :
    Clean (load f s) (1503+(n+20*1002)) (k+1002) := by
  have e := (g.pulse 19).field finish
  have y := cleanChain (Gate.read::compile (table f)) e
  rw [List.length_cons,length] at y
  have t := (((((y.pulse 16).field input).scan lead).put head.testBit 44).pulse 3).field Select.finish
  rw [show width finish=372 from rfl,show width input=284 from rfl,
    show lead.length=42 from rfl,show width Select.finish=56 from rfl] at t
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at t
  simpa only [load,pause,extract,header,insert,Pair.instruction,chain,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using t

def script : List Map → Tape → Tape
  | [],s => s
  | f::w,s => load f (script w s)

theorem cleanScript (w : List Map) (g : Clean s n k) :
    Clean (script w s) (1503*w.length+(n+20*(1002*w.length))) (k+1002*w.length) := by
  induction w with
  | nil => simpa [script] using g
  | cons f w ih =>
    rw [script,List.length_cons,
      show 1503*(w.length+1)+(n+20*(1002*(w.length+1)))=
        1503+(1503*w.length+(n+20*(1002*w.length))+20*1002) by omega,
      show k+1002*(w.length+1)=k+1002*w.length+1002 by omega]
    exact clean f ih

def result : List Map → Map
  | [],i => i
  | f::w,i => result w (f i)

theorem drive (w : List Map) (hn : 2≤n) (h : Meter.State x n i.val (false,false))
    (d : drop x n=script w s) :
    let y := steps x (1002*w.length)
    let j := n+1503*w.length
    Meter.State y j (result w i).val (false,false) ∧ drop y j=s := by
  induction w generalizing x n i with
  | nil => exact ⟨h,d⟩
  | cons f w ih =>
    obtain ⟨_,v,g⟩ := step (i:=i) (s:=script w s) f hn h d
    dsimp only
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 1002,Nat.add_comm _ 1503,
      steps_add,←Nat.add_assoc,result]
    exact ih (by omega) v g

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
