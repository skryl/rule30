import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarrySimulation

/-!
The raw column at site zero contains the transformed generated
bit. Eight steps later this same value is the center of the
decision at sites 5 through 9. Every surviving eighteen-step
rewrite obtains its corresponding raw bit on the same orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall

def sample (n : Nat) := idle (block n)+9
def carrier (n : Nat) (y x : Bool) := code.row (wordIn n y x)
def entry (n : Nat) (z : Row) := signal z (-6) (idle (block n)+3)
def result (n : Nat) (z : Row) := signal z 0 (sample n)
def current (n k : Nat) (z : Row) := signal z (place k) (visit (block n) k+3)

variable {n k t : Nat} {x y : Bool} {z : Row}

theorem initial (n : Nat) (y x : Bool) : packet (carrier n y x) (edge n) y x := by
  rw [carrier,installed];exact launch ..

theorem arrival_bits (p : packet z (edge n) y x) :
    entry n z=x ∧ result n z=(x ^^ y) ∧ ∀k,current n k z=value y x k :=
  ⟨(exposed (stored (n:=block n) p)).2.2.2,(exposed (tested_packet (n:=block n) p)).2.2.2,
    fun k => (exposed (returning (n:=block n) p k)).2.2.2⟩

theorem end_gate (n : Nat) (y x : Bool) :
    let z := carrier n y x
    result n z=run z (date n) 8 ∧
    (detector.fires (run z (date n)) ↔ result n z=true) ∧
    (detector.eventually z ↔ result n z=true) := by
  dsimp only
  rw [(arrival_bits (initial n y x)).2.1,carrier,installed,verdict,detects (test_strip n y x)]
  refine ⟨?_,Iff.rfl,Iff.rfl⟩
  have e := test_strip n y x 3
  rw [show (5:Int)+↑(3:Nat)=8 by decide] at e
  rw [e];cases y <;> cases x <;> decide +kernel

theorem generated_test (n : Nat) (y x : Bool) :
    let z := carrier n y x
    let a := entry n z
    let b := result n z
    let w := wordIn n y x
    let s := source w (firstAt (block n) y+a.toNat)
    let r := source w (testAt (block n) y+1)
    let f := source w (testAt (block n) y+b.toNat)
    a=x ∧ b=(a ^^ y) ∧ writes s (T b) ∧
      (CTS.next s).tape[s.tape.tail.length+1]?=some b ∧
      r=after (CTS.next s) (s.tape.tail.length+1) ∧ r.tape.head?=some b ∧
      writes f (if b then [] else U y) ∧
      (detector.eventually z ↔ b=true) := by
  dsimp only
  obtain ⟨a,b,_⟩ := arrival_bits (initial n y x)
  have e := (end_gate n y x).2.2
  rw [a,b]
  rw [b] at e
  obtain ⟨u,r,q,f⟩ := generated (block n) y x
  exact ⟨rfl,rfl,u,r,q,f,tested (block n) y x,e⟩

theorem every_lap (h : (x ^^ y)=false) (n k : Nat) :
    let z := carrier n y x
    let a := current n k z
    let b := current n (k+1) z
    let w := wordIn n y x
    let s := source w (lap (block n) y k+a.toNat)
    let t := source w (lap (block n) y (k+1)+1)
    b=(a ^^ y) ∧ writes s (U b) ∧ (CTS.next s).tape[s.tape.tail.length+1]?=some b ∧
      t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some b := by
  dsimp only
  have p := (arrival_bits (initial n y x)).2.2
  rw [p,p,value]
  exact ⟨rfl,lineage h (block n) k⟩

theorem alternating (n k : Nat) :
    current n (k+1) (carrier n true true)=(!current n k (carrier n true true)) ∧
      ¬detector.eventually (carrier n true true) := by
  have p := (arrival_bits (initial n true true)).2.2
  rw [p,p,value]
  simp only [Bool.xor_true,carrier,installed]
  exact ⟨trivial,no_alarm n true⟩

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
