import Rule30.DoubleTapeCascadePull

/-! A short synchronization certificate for an arbitrary upper row.
Reading the zero profile backwards, take the nearest forced 010 below
the current cut at each tick. Three blocks lead to a 37-block cycle,
whose net displacement is exactly one 4064-site period. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

/-- Each record contains nine 16-bit distances, one at each row
of the inverse including its two endpoints. -/
private def certificate : Nat :=
  0x1088108d1097109d10c110cc10d1110011041035103d104a10511056105a1071107510780fd30fe20fec0ff7100510101017101b10250f620f660f780f7c0f870fa00fb60fbb0fc30ef80f090f0f0f230f380f410f440f4a0f520e880e8c0e950e980ea70eb20eba0ee50ee80e270e2a0e320e3d0e400e4b0e4f0e690e780dad0dbf0dc70dd40de40dec0df10df90e170d270d300d400d590d610d6b0d880d8c0d9d0ca30ca90ccd0cd80cdd0d0c0d100d140d170c560c5d0c620c660c7d0c810c840c890c930bf80c030c110c1c0c230c270c310c390c460b840b880b930bac0bc20bc70bcf0bde0be80b1b0b2f0b440b4d0b500b560b5e0b620b740aa10aa40ab30abe0ac60af10af40b050b0b0a3e0a490a4c0a570a5b0a750a840a880a9109d309e009f009f809fd0a050a230a260a2e094c0965096d09770994099809a909bb09c308d908e408e90918091c09200923092c093c086e08720889088d08900895089f08a508c9081d0828082f0833083d084508520859085e079f07b807ce07d307db07ea07f407ff080d07500759075c0762076a076e07800784078f06bf06ca06d206fd070007110717072b0740065806630667068106900694069d06a006af05fc060406090611062f0632063a064506480579058305a005a405b505c705cf05dc05ec04f505240528052c052f053805480561056904950499049c04a104ab04b104d504e004e5043b043f04490451045e0465046a046e048503da03df03e703f60400040b04190424042b0368036e0376037a038c0390039b03b403ca02de0309030c031d03230337034c035503580273028d029c02a002a902ac02bb02c602ce0215021d023b023e024602510254025f026301ac01b001c101d301db01e801f80200020501340138013b01440154016d0175017f019c00d100d600d900e900f3010301060120012400610067006c008e0091009c00ae00b400c10010001400240029002d00320043004c0051

private def entry (r t : Nat) := (certificate >>> (16*(9*r+t))) &&& 65535
private def index (r : Nat) := if r<3 then r else 3+(r-3)%37
private def turns (r : Nat) := (r-3)/37
private def depth (r t : Nat) : Nat := entry (index r) t+4064*turns r
private def extended := 0xdba13d6ba7b3695b ||| (key <<< 64)

private theorem cycle (r : Fin 40) :
    entry r.val 8≤16+110*r.val ∧
    entry r.val 0+16=
      (if r.val=39 then entry 3 8+4064 else entry (r.val+1) 8) := by
  decide +revert +kernel

private theorem table (r : Fin 40) (t : Fin 8) :
    let d := entry r.val t.val
    let w := evolve extended (t.val+1)
    entry r.val (t.val+1)+2≤d ∧ 20≤d ∧ d<4368 ∧
    (3≤r.val → 300≤d) ∧ w.testBit (4367-d)=false ∧
    w.testBit (4367-d+1)=true ∧ w.testBit (4367-d+2)=false := by
  decide +revert

private theorem small (r : Nat) : index r<40 := by unfold index;split <;> omega

private theorem size (r : Nat) : depth r 8≤16+110*r := by
  have a := (cycle ⟨index r,small r⟩).1
  dsimp only at a
  rw [depth]
  have eq : r=index r+37*turns r := by unfold index turns;split <;> omega
  omega

private theorem hop (r : Nat) : depth r 0+16=depth (r+1) 8 := by
  have a := (cycle ⟨index r,small r⟩).2
  dsimp only at a
  unfold depth
  have eq : r=index r+37*turns r := by unfold index turns;split <;> omega
  by_cases last : index r=39
  · have next : index (r+1)=3 ∧ turns (r+1)=turns r+1 := by
      unfold index turns at *
      split <;> split at * <;> omega
    rw [if_pos last] at a
    rw [next.1,next.2]
    omega
  have next : index (r+1)=index r+1 ∧ turns (r+1)=turns r := by
    unfold index turns at *
    split <;> split at * <;> omega
  rw [if_neg last] at a
  rw [next.1,next.2]
  omega

private theorem bits : Fits ether (-4368) 4368 extended := by
  apply Fits.join (m:=64) (n:=4304) (by
    intro i hi
    have a (k : Fin 64) : ether (-4368+k.val)=(0xdba13d6ba7b3695b:Nat).testBit k.val := by
      decide +revert +kernel
    exact a ⟨i,hi⟩) _ (by decide)
  intro i hi
  rw [ether,if_neg (by omega),show ((-4368:Int)+↑(64:Nat)+i+4304).toNat=i by omega]

private theorem findPeak (j : Int) (r t : Nat) (lt : t<8) :
    depth r (t+1)+2≤depth r t ∧
    Peak (frame (profile j) (t+1)) (j-depth r t-1) := by
  obtain ⟨step,lower,upper,away,a,b,c⟩ := table ⟨index r,small r⟩ ⟨t,lt⟩
  dsimp only at step lower upper away a b c
  refine ⟨by unfold depth;omega,?_⟩
  let d := entry (index r) t
  let base := j-4368-4064*turns r
  let z : Row := fun i => extended.testBit (i-base).toNat
  have packed : Packed z base extended := by
    intro i
    unfold z
    rw [show (base+↑i-base).toNat=i by omega]
  have same (i : Nat) (lo : 4367-d≤i) (hi : i≤4367-d+18) :
      profile j (base+i)=z (base+i) := by
    rw [packed,←bits _ (by unfold d at *;omega),profile,
      show base+↑i-j= -4368+↑i-4064*turns r by unfold base;omega]
    by_cases e : turns r=0
    · rw [e,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    have h := away (by unfold turns at e;unfold index;split <;> omega)
    rw [ether.periodic _ (by unfold d at *;omega),ether.periodic _ (by unfold d at *;omega),
      show (-4368+(i:Int)-4064*turns r+4304)%4064=(-4368+(i:Int)+4304)%4064 by omega]
  have eq (m : Nat) (bound : m≤2) :
      frame (profile j) (t+1) (base+↑(4367-d+m:Nat))=
        (evolve extended (t+1)).testBit (4367-d+m) := by
    rw [←packed.after]
    apply light_cone
    intro i low high
    have p := same (i-base).toNat (by omega) (by omega)
    rwa [show base+↑(i-base).toNat=i by omega] at p
  have e : j-depth r t-1=base+↑(4367-d:Nat) := by unfold base depth d;omega
  rw [Peak,e,show base+↑(4367-d:Nat)+1=base+↑(4367-d+1:Nat) by omega,
    show base+↑(4367-d:Nat)+2=base+↑(4367-d+2:Nat) by omega]
  exact ⟨(eq 0 (by decide)).trans a,(eq 1 (by decide)).trans b,(eq 2 (by decide)).trans c⟩

private theorem recover {x y : Row} {i : Int} (p : Peak (frame y 1) i)
    (eq : ∀ j<i+3, frame x 1 j=frame y 1 j) :
    ∀ j<i+1, x j=y j := by
  have q : Peak (frame x 1) i := by
    rw [Peak,eq i (by omega),eq (i+1) (by omega),eq (i+2) (by omega)]
    exact p
  have go (k : Nat) (j : Int) (lo : i-k≤j) (hi : j≤i) : x j=y j := by
    induction k generalizing j with
    | zero => rw [show j=i by omega,q.pin,p.pin]
    | succ k ih =>
      by_cases same : j=i
      · rw [same,q.pin,p.pin]
      have u := eq j (by omega)
      have v : (x (j+1) || x (j+2))=(y (j+1) || y (j+2)) := by
        by_cases last : j+1=i
        · rw [last,q.pin,p.pin,Bool.true_or,Bool.true_or]
        rw [ih (j+1) (by omega) (by omega),ih (j+2) (by omega) (by omega)]
      rw [tick,tick,v] at u
      exact (show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ u
  exact fun j h => go (i-j).toNat _ (by omega) (by omega)

private theorem inverse {x : Row} {j : Int} {r : Nat}
    (given : ∀ i<j-depth r 8, frame x 8 i=frame (profile j) 8 i) :
    ∀ i<j-depth r 0, x i=profile j i := by
  have go (d t : Nat) (eq : d+t=8) :
      ∀ i<j-depth r t, frame x t i=frame (profile j) t i := by
    induction d generalizing t with
    | zero => rw [show t=8 by omega];exact given
    | succ d ih =>
      obtain ⟨step,p⟩ := findPeak j r t (by omega)
      rw [add] at p
      intro i h
      apply recover p _ i (by omega)
      intro k hk
      rw [←add,←add]
      exact ih (t+1) (by omega) _ (by omega)
  simpa only [Ruler.origin] using go 8 0 (by decide)

private theorem far (u : Row) (r : Nat) :
    ∀ i<anchor r+16-depth r 8, pull u [] r i=profile (anchor r) i := by
  induction r generalizing u with
  | zero =>
    intro i hi
    have : i<200 := by rw [show depth 0 8=16 by decide] at hi;unfold anchor at hi;omega
    exact if_pos this
  | succ r ih =>
    have prev (i : Int) (hi : i<anchor (r+1)-depth r 8) :
        frame (pull u [] (r+1)) 8 i=frame (profile (anchor (r+1))) 8 i := by
      have limit : 16≤depth r 8 := by
        cases r with
        | zero => decide
        | succ r => rw [←hop];omega
      rw [pull.step,profile.advance _ _ (by omega),
        show anchor (r+1)-16=anchor r by unfold anchor;omega]
      exact ih _ _ (by unfold anchor at *;omega)
    intro i hi
    exact inverse prev _ (by rw [←hop] at hi;omega)

theorem pull.short (u : Row) (r : Nat) (i : Int) (lo : i<anchor r-110*r) :
    pull u [] r i=profile (anchor r) i :=
  far u r i (by have := size r;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
