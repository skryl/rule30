import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryLink

/-!
Two causal tests at fixed cells after the long delay.
At site −7 change y while preserving the incoming x. At
site 0 change the actual exclusive-or observation. Both
interventions invert the detector at its normal test time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall
open Double (power power_sweep)

def storedRow (n : Nat) (y x : Bool) :=
  run (carrier n y x) (idle (block n))

def alter (n : Nat) (y x : Bool) :=
  Payload.flip (run (carrier n y x) (sample n)) 0

variable {n k i j d w : Nat} {z : Row} {x y : Bool} {p : Int}

theorem slide (h : Switch.Strip z p w) (d : Nat) :
    Switch.Strip (run z d) (p+↑d) (power d w) := by
  intro j
  have q := h.after d j
  rw [Ruler.frame,←power_sweep,show p+↑j+↑d=p+↑d+↑j by omega] at q
  exact q

theorem toggle (h : Switch.Strip z p w) (j : Nat) :
    Switch.Strip (Payload.flip z (p+↑j)) p (w ^^^ 2^j) := by
  intro i
  rw [Payload.flip,Growth.replace,h,h,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : j=i
  · subst i;simp
  rw [if_neg (by omega),decide_eq_false a,Bool.xor_false]

theorem stored_strip (n : Nat) (y x : Bool) :
    Switch.Strip (storedRow n y x) (-12) (bits y x) := by
  have e := slide (field n y x) (idle (block n))
  rw [show edge n-6+↑(idle (block n))= -12 by unfold edge start arrival;omega,
    show power (idle (block n)) (bits y x)=bits y x by
      rw [show idle (block n)=16*(9*(n+1))+0 by rw [length];omega,periods];rfl] at e
  rw [storedRow,carrier,installed]
  exact e

theorem at_station (n : Nat) (y x : Bool) :
    Switch.Strip (run (carrier n y x) (sample n)) (-3) (power 9 (bits y x)) := by
  rw [sample,run_add]
  exact slide (stored_strip n y x) 9

theorem control (n : Nat) (y x : Bool) :
    let v := Payload.flip (storedRow n y x) (-7)
    burst (signal v (-6)) 0 (!y) x ∧
    burst (signal v 0) 6 (!y) (x ^^ !y) ∧
    (detector.fires (run v 17) ↔ (x ^^ !y)=true) := by
  have p := toggle (stored_strip n y x) 5
  rw [show (-12:Int)+↑(5:Nat)= -7 by decide,
    show (bits y x ^^^ 2^5)=bits (!y) x by cases y <;> cases x <;> decide] at p
  have a := strip_packet (z:=Payload.flip (storedRow n y x) (-7)) (i:= -6) (y:= !y) (x:=x)
    (by rw [show (-6:Int)-6= -12 by decide];exact p)
  have r := slide p 17
  rw [show power 17 (bits (!y) x)=power 1 (bits (!y) x) by cases x <;> cases y <;> decide +kernel] at r
  have b := a.six
  rw [show (-6:Int)+6=0 by decide] at b
  rw [show (-12:Int)+↑(17:Nat)=5 by decide] at r
  exact ⟨a.trace,exposed b,detects r⟩

theorem altered (n : Nat) (y x : Bool) :
    Switch.Strip (run (alter n y x) 8) 5 (power 1 (bits y (!x))) := by
  have h := slide (toggle (at_station n y x) 3) 8
  rw [show power 8 (power 9 (bits y x) ^^^ 2^3)=power 1 (bits y (!x))
    by cases y <;> cases x <;> decide +kernel] at h
  exact h

theorem prior (n : Nat) (y x : Bool) (l : i<8) :
    ¬detector.fires (run (alter n y x) i) := by
  intro h
  obtain ⟨_,_,a,b,c⟩ := (fires _).mp h
  have z := initial n y x
  have g := aligned z
  have e := offset n
  have f (q : Int) (p : (i:Int)<q) :
      run (alter n y x) i q=run (carrier n y x) (sample n+i) q := by
    rw [run_add]
    exact ((Payload.difference _ 0).after i).2 _ (by omega)
  by_cases k : i≤5
  · rw [f _ (by omega),Payload.outside (Edge.empty z) _ _ (by unfold date at e;unfold sample;omega)] at c
    contradiction
  rcases show i=6 ∨ i=7 by omega with r|r
  · rw [f _ (by omega),show sample n+i=date n-3+1 by unfold sample date;omega,
      run_add,show (7:Int)=8+1-2 by decide,g.half.two] at a
    contradiction
  rw [f _ (by omega),show sample n+i=date n-3+2 by unfold sample date;omega,
    run_add,show (8:Int)=8+2-2 by decide,Edge.two g.xor] at b
  contradiction

theorem later (n : Nat) (y x : Bool) (k : Nat) :
    run (alter n y x) (6+18*k) (place k)=(!current n k (carrier n y x)) := by
  have h := ((Payload.difference (run (carrier n y x) (sample n)) 0).after (6+18*k)).1
  rw [←run_add,show (0:Int)+↑(6+18*k:Nat)=place k by unfold place;omega,
    show sample n+(6+18*k)=visit (block n) k+3 by unfold sample visit;omega] at h
  exact (by decide : ∀a b : Bool,a≠b → a=(!b)) _ _ h

theorem generated_flip (n : Nat) (y x : Bool) :
    let z := carrier n y x
    let f := alter n y x
    f 0=(!result n z) ∧ (∀t<8,¬detector.fires (run f t)) ∧
      (detector.fires (run f 8) ↔ ¬detector.fires (run z (date n))) ∧
      (∀k,run f (6+18*k) (place k)=(!current n k z)) := by
  dsimp only
  refine ⟨by simp [alter,Payload.flip,Growth.replace,result,signal],fun _ l => prior n y x l,?_,
    later n y x⟩
  rw [detects (altered n y x),(end_gate n y x).2.1,(arrival_bits (initial n y x)).2.1]
  cases x <;> cases y <;> decide

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
