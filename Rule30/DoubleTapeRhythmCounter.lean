import Rule30.DoubleTapeRhythmHigh
import Rule30.DoubleTapeGeometricPair

/-! An unbounded geometric countdown and a signed two-bit operand
share their initial cells with the fixed, indefinitely running gate.
The first two selector decisions read the operand. One physical edit
selects between 01 and 10 and changes the arithmetic read at every
positive return, through the signed write at zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Ruler
open Direction (Timer loadCount prepared rawPair change)
set_option Elab.async false

def feeder (n : Nat) (p u v : Bool) := mount (loadCount n p u v) 175

def imprint (p u v : Bool) :=
  if p then 82516+2*(!u).toNat+(!(u ^^ v)).toNat
  else 82528+2*u.toNat+v.toNat

theorem feeder.core (n : Nat) (p u v : Bool) : Core (feeder n p u v) 175 :=
  mount.ready _ _

theorem feeder.timer (n : Nat) (p u v : Bool) : Timer (feeder n p u v) n p u v :=
  (loadCount.ready n p u v).timer.copy (fun j hj => mount.high _ _ _ (by omega))

private theorem prepared_high (p u v : Bool) (i : Int) (hi : 201≤i) :
    prepared p u v i=stock 58 i := by
  rw [Direction.prepared,Ruler.same (Direction.paired.install p false (!p) u v).2.2 _ _ hi,
    DoubleTape.phase]

theorem feeder.tail (n : Nat) (p u v : Bool) (i : Int) (hi : 201≤i) :
    feeder n p u v i=clear (stock 58) (rightCell 201 (Direction.count n)) i := by
  rw [feeder,mount.high _ _ _ (by omega),Direction.loadCount,clear,clear,
    prepared_high p u v i hi]

theorem feeder.returns (n : Nat) (p u v : Bool) :
    Returns (feeder n p u v) (rightCell 201 (Direction.count n)) := by
  have high (j : Int) (hj : rightCell 201 (Direction.count n)+1≤j) :
      feeder n p u v j=stock 58 j :=
    (feeder.tail n p u v j (by unfold rightCell at *;omega)).trans (if_neg (by omega))
  intro m i hi
  rw [Ruler.same high _ _ (by omega),high i (by omega),DoubleTape.phase,stock,stock]
  exact Compass.bit.same (by omega)

theorem feeder.strip (n : Nat) (p u v : Bool) :
    Fits (feeder n p u v) 184 17 (imprint p u v) := by
  have table (p u v : Bool) :
      evolve (Direction.branchWord p false (!p) u v ||| (Direction.stockWord <<< 17)) 58
        &&& 131071=imprint p u v := by decide +revert +kernel
  intro i hi
  rw [(feeder.timer n p u v).2 _ (by omega) (by omega),Direction.prepared,
    ←table,Nat.testBit_and,show 131071=Rule30.Plan.Packed.ones 17 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
  exact Direction.Strip.slice (width:=17) (Direction.paired.install p false (!p) u v)
    58 i (by decide) hi

def firstData (p u v : Bool) := if p then u || !v else u && v
def nextData (p u v : Bool) := if p then !u && v else !u

private theorem packet (n : Nat) (p u v : Bool) :
    Fits (feeder n p u v) 173 28 (1208 ||| (imprint p u v <<< 11)) := by
  have one : Fits (feeder n p u v) 173 2 0 := by
    intro i hi
    rw [(feeder.core n p u v).1 _ (by omega)]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have low : Fits (feeder n p u v) 173 11 1208 :=
    one.join (feeder.core n p u v).2 (by decide)
  exact low.join (feeder.strip n p u v) (by decide)

private theorem selectEq {a b c d e f : Bool} (x : a=b) (y : c=d) (z : e=f) :
    select a c e=select b d f := by rw [x,y,z]

theorem feeder.read (n : Nat) (p u v : Bool) :
    let x := feeder n p u v
    signal x 175 0=firstData p u v ∧ signal x 175 1=nextData p u v := by
  let x := feeder n p u v
  let z := 1208 ||| (imprint p u v <<< 11)
  let y : Row := fun j => z.testBit (j-173).toNat
  have packed : Packed y 173 z := by
    intro i
    unfold y
    rw [show ((173:Int)+i-173).toNat=i by omega]
  have read (i : Nat) (hi : i<3) :
      run x 11 (184+i)=(evolve z 11).testBit i := by
    rw [←packed.after,frame,show (173:Int)+i+↑(11:Nat)=184+i by omega]
    apply light_cone
    intro j lo top
    have e := ((packet n p u v) (j-173).toNat (by omega)).trans
      (packed (j-173).toNat).symm
    rwa [show (173:Int)+↑(j-173).toNat=j by omega] at e
  have table (p u v : Bool) :
      selected (imprint p u v)=firstData p u v ∧
      selected (evolve (1208 ||| (imprint p u v <<< 11)) 11)=nextData p u v := by
    decide +revert +kernel
  have live := feeder.core n p u v
  refine ⟨(live.mux 0).1.trans ?_,(live.mux 1).1.trans ?_⟩
  · exact (selectEq (feeder.strip n p u v 0 (by decide))
      (feeder.strip n p u v 1 (by decide))
      (feeder.strip n p u v 2 (by decide))).trans (table p u v).1
  exact (selectEq (read 0 (by decide)) (read 1 (by decide))
    (read 2 (by decide))).trans (table p u v).2

theorem feeder.command (n : Nat) (p u v : Bool) (i : Nat) (hi : i≤n) :
    let x := feeder n p u v
    let y := frame x (129280*i)
    let hit := frame y 5911 200
    Timer y (n-i) p u v ∧ Direction.second (frame y 24)=rawPair u v ∧ hit=decide (i=n) ∧
      Direction.second (frame y 5922)=(rawPair u v+change p hit)%4 := by
  have f := (feeder.timer n p u v).remaining hi
  obtain ⟨a,b,c⟩ := f.command
  rw [a] at c
  exact ⟨f,a,b.trans (decide_eq_decide.mpr (by omega)),c⟩

theorem feeder.switch (n : Nat) :
    let x := feeder n false false true
    let y := feeder n false true true
    x 185=false ∧ y 185=true ∧ (∀ j≠185, y j=x j) ∧
    Rise x 175 0 ∧ signal y 175 0=true ∧ signal y 175 1=false ∧ Exchange x 175 := by
  have a := feeder.read n false false true
  have b := feeder.read n false true true
  have e : Rise (feeder n false false true) 175 0 := a
  refine ⟨(feeder.strip n false false true 1 (by decide)).trans (by decide),
    (feeder.strip n false true true 1 (by decide)).trans (by decide),?_,e,b.1,b.2,
    (feeder.core n false false true).exchange e.1 e.2⟩
  intro i hi
  by_cases low : i<184
  · unfold feeder mount
    split
    · rfl
    rw [if_pos (by omega),if_pos (by omega)]
  by_cases big : 201≤i
  · rw [feeder.tail _ _ _ _ _ big,feeder.tail _ _ _ _ _ big]
  have table (i : Fin 17) : i.val≠1 →
      (imprint false true true).testBit i.val=(imprint false false true).testBit i.val := by
    decide +revert +kernel
  rw [show i=184+↑(i-184).toNat by omega,feeder.strip _ _ _ _ _ (by omega),
    feeder.strip _ _ _ _ _ (by omega)]
  exact table ⟨(i-184).toNat,by omega⟩ (by dsimp only;omega)

theorem feeder.unbounded (n : Nat) (p u v : Bool) :
    let x := feeder n p u v
    ∃ r, Transit.Front.Rays x 1111 r ∧
      ∀ k, ∃ m≤12, ∀ n, ∃ i, n≤i ∧ i≤n+7 ∧
        let j := i+gap k m
        Comparison (frame x (11*i)) (frame x (11*j)) (175-11*j) (r k) := by
  have h := feeder.core n p u v
  obtain ⟨r,g,_⟩ := h.rays (feeder.returns n p u v)
  exact ⟨r,g,h.compare g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
