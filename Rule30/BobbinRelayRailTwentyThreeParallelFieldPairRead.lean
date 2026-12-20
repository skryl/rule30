import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Both bits are simultaneously exposed on adjacent physical cells eight ticks into the identity operation. Neither reading requires locating the marker in a temporal window.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

def exposed (x : Tape) (n : Nat) : Bits := (steps x 8 (n+2),steps x 8 (n+3))
def prior (p : Bits) := ((label p).take 8).reverse

private theorem eight (f : Mark x n (label p)) : trace (steps x 8) n 8=prior p := by
  have v := (Live.split (x:=x) (n:=n) (u:=prior p) (a:=(label p).drop 8)
    (by unfold prior;rw [List.reverse_reverse,List.take_append_drop];exact f.future)).1
  have g : (prior p).length=8 := by
    obtain ⟨u,w⟩ := p
    cases u <;> cases w <;> rfl
  rw [At,g] at v
  exact v

theorem observe (f : Mark x n (label p)) (g : drop x n=Gate.read.load s) :
    exposed x n=p := by
  rw [Gate.load] at g
  obtain ⟨w,_⟩ := Stage.unpack g
  have e (i : Nat) (l : i<13) : steps x 8 (n+i)=
      (Repeat.manyBits (prior p) Gate.read.head).testBit i := by
    change drop (steps x 8) n i=_
    have z := fillLocalMany (x:=drop x n) (y:=Gate.read.head.testBit) w (prior p) i l
    rw [Repeat.before,eight f,z,Repeat.many_ok]
  rw [exposed,e 2 (by decide),e 3 (by decide)]
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> decide +kernel

theorem physical {t : Nat} (f : exposed (steps x t) n=p) :
    Rule30.run (row x) (t+8) (↑(t+8:Nat)-↑(n+2:Nat))=p.1 ∧
    Rule30.run (row x) (t+8) (↑(t+8:Nat)-↑(n+3:Nat))=p.2 := by
  have q : atTime x (t+8) (n+2)=p.1 := by
    rw [run_eq,steps_add]
    exact congrArg Prod.fst f
  have r : atTime x (t+8) (n+3)=p.2 := by
    rw [run_eq,steps_add]
    exact congrArg Prod.snd f
  simp only [atTime,Cascade.frame,Int.zero_add] at q r
  exact ⟨q,r⟩

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
