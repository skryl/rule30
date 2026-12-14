import Rule30.Quad.Fresh

/-!
At tick 1088 the old carrier's physical bit is at site 3. The new
site 26 supplies the other operand. The output travels right through
all 21 flight positions, and the same controller can read again.
-/
namespace Rule30.Quad.Fresh
open Station (Ready)
open Compact (processor)
open Center.Reverse (word short)
open Center (word_bit)
open ReturnMemory (Out)

def inputs (b old data : Bool) := assign (assign (revisit b) 3 (!old)) 26 data

private def variant (b old data : Bool) : Nat :=
  ((snapshot b &&& 0xffdfffffb) ||| ((!old).toNat <<< 2)) ||| (data.toNat <<< 25)

private theorem fields : ∀ b old data : Bool, ∀ i : Fin 36,
    (variant b old data).testBit i.val =
    if i.val=25 then data else if i.val=2 then (!old) else (snapshot b).testBit i.val :=
  by decide +kernel

private theorem truth : ∀ b old data : Bool,
    let n := variant b old data
    n<2^36 ∧ n%8192 = Station.carrier old ∧ Probe.test n=(old && data) := by decide +kernel

theorem operands (b old data : Bool) :
    Ready (inputs b old data) processor old ∧
    Probe.event (inputs b old data) 0 = (old && data) := by
  let y := inputs b old data
  let n := variant b old data
  have h := loaded b
  have a : Packet.Has y 1 36 n := by
    intro i hi
    have z := fields b old data ⟨i,hi⟩
    simp only at z
    rw [show n=variant b old data by rfl,z,h.2 i hi]
    unfold y inputs assign
    simp only [show ((1:Int)+↑i=26) = (i=25) by apply propext;omega,
      show ((1:Int)+↑i=3) = (i=2) by apply propext;omega]
  obtain ⟨bd,low,value⟩ := truth b old data
  have full : word y 1 36=n := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<36
    · rw [word_bit _ _ lt,←a i lt]
    have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 36≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bd le)]
  have first : word y 1 13=n%8192 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow]
    by_cases lt : i<13
    · rw [word_bit _ _ lt,←a i (by omega),decide_eq_true lt,Bool.true_and]
    have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) le),
      decide_eq_false lt,Bool.false_and]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [inputs,assign,if_neg (by omega),assign,if_neg (by omega)]
    exact h.1.left i
  · change Out y 0 old
    rw [Out,Center.Cycle.Member,Int.zero_add,first]
    unfold n
    rw [low]
    cases old <;> decide +kernel
  change Probe.event y 0 = _
  rw [Probe.event,Int.zero_add,full]
  exact value

theorem fixed (b : Bool) : inputs b true (!b) = revisit b := by
  have p := fresh b
  funext i
  rw [inputs,assign,assign]
  split
  · subst i;exact p.2.symm
  split
  · subst i;exact p.1.symm
  rfl

theorem gate (b old data : Bool) :
    let z := inputs b old data
    run z 35 1=(old && data) ∧
    (∀ i : Nat, i<21 → run z (64+10*i) (-20+i)=(!(old && data))) ∧
    Ready (run z 272) processor (!(old && data)) := by
  obtain ⟨p,e⟩ := operands b old data
  have a := p.read
  have y := p.next
  rw [e] at a y
  refine ⟨a,?_,y⟩
  intro i hi
  have r := p.flight i hi
  rw [e] at r
  rw [show 64+10*i=45+17+(10*i+2) by omega,
    show (-20:Int)+↑i= -↑(21:Nat)+↑i+1 by omega]
  exact r

/-- The new site is an essential input under either early history.
Only site 26 is changed in this comparison. -/
theorem rewrite (b data : Bool) :
    let z := assign (revisit b) 26 data
    run z 35 1=data ∧
    (∀ i : Nat, i<21 → run z (64+10*i) (-20+i)=(!data)) ∧
    Ready (run z 272) processor (!data) := by
  have h := gate b true data
  have e : inputs b true data = assign (revisit b) 26 data := by
    have same : assign (revisit b) 3 false = revisit b := by
      funext i
      rw [assign]
      split
      · subst i;exact (fresh b).1.symm
      rfl
    rw [inputs,Bool.not_true,same]
  dsimp only at h
  rwa [e,Bool.true_and] at h

/-- One unedited orbit, including the physical delivery after the gate. -/
theorem autonomous :
    start 26=false ∧ run start 35 1=false ∧ run start 1088 26=true ∧
    run start 1123 1=true ∧
    (∀ i : Nat, i<21 → run start (1152+10*i) (-20+i)=false) ∧
    Ready (run start 1360) processor false := by
  have f := (fresh false).2
  rw [original] at f
  have z := gate false true true
  dsimp only at z
  rw [show inputs false true true = run start 1088 from (fixed false).trans original] at z
  refine ⟨blank _ (by decide),observed,f,?_,?_,?_⟩
  · rw [show 1123=1088+35 by decide,run_add]
    exact z.1
  · intro i hi
    rw [show 1152+10*i=1088+(64+10*i) by omega,run_add]
    exact z.2.1 i hi
  rw [show 1360=1088+272 by decide,run_add]
  exact z.2.2

end Rule30.Quad.Fresh
