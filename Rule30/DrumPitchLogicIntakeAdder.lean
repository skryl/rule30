import Rule30.DrumPitchLogicIntakeAdderTable
import Rule30.DrumPitchLogicIntakeFold

/-! An ordinary Rule 30 orbit computes a full adder in the two
physical input lanes of a programmable register. A single subsequent
update implements any pair of symmetric three-input functions. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Adder
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def decoder : Fold := ⟨198,route,result,length,guarded,checked⟩

def select (f g : Nat → Bool) : Update := fun u =>
  let n := 2*(front u).toNat+(rear u).toNat
  mk (f n) (g n)

theorem read (a c d : Bool) (tail : Row) (p : Program) {R : Nat} (h : 2≤R) :
    let x := decoder.row (Pair.Write.source p h) a c d tail
    run x 485 (-217)=a ∧ run x 4697 (-2161)=c ∧ run x 4697 (-2158)=a ∧
    run x 14525 (-6697)=carry a c d ∧ run x 14525 (-6694)=sum a c d ∧
    run x 14525 (-6692)=(!(carry a c d && sum a c d)) ∧
    2*(run x 14525 (-6697)).toNat+(run x 14525 (-6694)).toNat=a.toNat+c.toNat+d.toNat := by
  have u := (decoder.firstCard (Pair.Write.source p h) a c d tail).2.2.1
  have v := (decoder.secondCard (Pair.Write.source p h) a c d tail).2
  have z := decoder.observe a c d tail p h 0
  have b : ∀i j,front (mk i j)=i := by decide
  have e : ∀i j,rear (mk i j)=j := by decide
  rw [Fold.location] at u
  rw [Triple.Displays,Fold.location,Fold.location] at v
  simp only [state,show decoder.result=result by rfl,result,status,b,e,Fold.location,
    Nat.mul_zero,Nat.add_zero,show decoder.stop=372 by rfl] at z
  refine ⟨u,v.1,v.2.1,z.1,z.2.1,z.2.2.1,?_⟩
  dsimp only
  have frontBit : run (decoder.row (Pair.Write.source p h) a c d tail) 14525 (-6697)=carry a c d := z.1
  have rearBit : run (decoder.row (Pair.Write.source p h) a c d tail) 14525 (-6694)=sum a c d := z.2.1
  rw [frontBit,rearBit]
  exact arithmetic a c d

/-- The same ultimately periodic western stock and the same fixed
eastern background work for every assignment of the three sites.
The 40-block update reads the population count and writes two new
input bits for a further slot. -/
theorem literal (f g : Nat → Bool) (tail : Row) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,7825≤i → x i=tail i) ∧
      ∀a c d,
        let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        let n := a.toNat+c.toNat+d.toNat
        run y 485 (-217)=a ∧ run y 4697 (-2161)=c ∧ run y 4697 (-2158)=a ∧
        run y 14525 (-6697)=carry a c d ∧ run y 14525 (-6694)=sum a c d ∧
        2*(run y 14525 (-6697)).toNat+(run y 14525 (-6694)).toNat=n ∧
        run y 16085 (-7417)=f n ∧ run y 16085 (-7414)=g n ∧
        run y 16085 (-7412)=(!(f n && g n)) := by
  let p : Program := fun _ => select f g
  have h : 2≤(2:Nat) := by decide
  let s := Pair.Write.source p h
  refine ⟨decoder.row s false false false tail,
    decoder.periodic false false false tail p h 0 1 (by decide) (fun _ _ => rfl),
    decoder.exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  obtain ⟨u,v,w,k,l,_,eq⟩ := read a c d tail p h
  have z := decoder.observe a c d tail p h 1
  have b : ∀i j,front (mk i j)=i := by decide
  have e : ∀i j,rear (mk i j)=j := by decide
  simp only [state,p,select,show decoder.result=result by rfl,result,status,b,e,
    arithmetic,Fold.location,show decoder.stop=372 by rfl] at z
  exact ⟨u,v,w,k,l,eq,z.1,z.2.1,z.2.2.1⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Adder
