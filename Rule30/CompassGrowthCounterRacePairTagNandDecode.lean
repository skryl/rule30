import Rule30.CompassGrowthCounterRacePairTagNandWatch

/-!
Three finite lookup tables for the complete active tape, at
the first command of the input pair and thereafter. No previous
queue is passed to a table. The third phase may refer to two
samples from the preceding tick to recognize the short tapes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand

def aWord (z : Row) : Tape :=
  if z 6 then [z 8] else if z 9 then [z 8,second z] else []

def bWord (z : Row) : Tape :=
  if z 6 then
    if z 9 then [!z 10] else [!z 10,z 9]
  else [z 8]

def cWord (prev z : Row) : Tape :=
  if prev 6 then
    if z 8 then
      if z 9 then [!z 8] else [!z 8,!z 9,!z 9]
    else if prev 10 then [] else [!z 8,!z 8]
  else []

variable {z : Row} {x y : Bool}

theorem Gate.fifo (g : Gate z y) (x : Bool) :
    let a := pointIn z x
    let b := step a
    let c := step b
    aWord a=[x,y] ∧ bWord b=y::single x ∧ cWord b c=single x ++ double y := by
  obtain ⟨u,v,d⟩ := g.visible x
  obtain ⟨p,_,q,r⟩ := g.pins x
  obtain ⟨w,f⟩ := (g.nand x).2.2
  have l : pointIn z x 6=false := by
    rw [pointIn,Growth.replace,if_neg (by decide),g.loaded.six]
  rw [readA] at u
  dsimp only
  rw [aWord,bWord,cWord,l,d,u,v,p,q,r,w,f]
  cases x <;> cases y <;> simp [single,double]

theorem Last.fifo (g : Last z) :
    aWord z=[true] ∧ bWord (step z)=[false] ∧ cWord (step z) (run z 2)=[] := by
  have e : step z 8=false := by
    have a := g.read.2
    rwa [readB,g.route,if_neg (by decide)] at a
  simp [aWord,bWord,cWord,g.six,g.eight,g.route,e]

theorem Gate.finish (g : Gate z false) : aWord (run z 11)=[] := by
  obtain ⟨n,rfl⟩ := g.cold rfl
  have p : endNow (run (PairTag.cold n) 11) := by
    change endNow (run (run (seed n (some false)) (tick n)) 11)
    rw [←run_add,tick_eq,Nat.add_assoc]
    exact (late_window n 17 (by decide)).2.1.mpr rfl
  simp [aWord,p.1,p.2.2.2.1]

theorem active (n : Nat) (x y : Bool) :
    let r := run (code.row (input n x y))
    let t := tick n
    aWord (r t)=[x,y] ∧ bWord (r (t+1))=y::single x ∧
    cWord (r (t+1)) (r (t+2))=single x ++ double y := by
  rw [encoded]
  dsimp only
  rw [run_add _ _ 1,run_add _ _ 2,arrives]
  exact (initial n y).fifo x

theorem last_words (n : Nat) :
    let r := run (code.row (input n false true))
    let t := tick n+11
    aWord (r t)=[true] ∧ bWord (r (t+1))=[false] ∧
    cWord (r (t+1)) (r (t+2))=[] ∧
    aWord (run (code.row (input n true false)) t)=[] := by
  rw [encoded,encoded]
  dsimp only
  rw [run_add _ (tick n+11) 1,run_add _ (tick n+11) 2,
    run_add _ (tick n) 11,run_add _ (tick n) 11,arrives,arrives,(initial n false).same]
  have f := (last ((initial n true).live rfl)).fifo
  exact ⟨f.1,f.2.1,f.2.2,(initial n false).finish⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
