import Rule30.DoubleTapeProbeCarry

/-! Two one-site experiments on the retained register.
The first changes the arithmetic polarity. The second changes
only the written low bit and measures its effect one place above
the low digit at the next opening. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
open Ruler
set_option Elab.async false

def flip (x : Row) (j : Int) : Row := fun k => if k=j then !x k else x k

variable {x : Row} {r b : Bool} {d : Digit} {n i : Nat}

theorem flip.single (x : Row) (j k : Int) : flip x j k≠x k ↔ k=j := by
  by_cases e : k=j
  · simp [flip,e]
  simp [flip,e]

theorem init.single (d : Digit) (b : Bool) (n : Nat) (j : Int) :
    init false d b n j≠init true d b n j ↔ j= -9 := by
  by_cases a : -10≤j ∧ j< -2
  · have e : ∀ k : Digit, ∀ u, ∀ v : Fin 8,
        (code false k u).testBit v.val≠(code true k u).testBit v.val ↔ v.val=1 :=
      by decide +kernel
    rw [init,init,row,row,if_pos a.2,if_pos a.2,if_neg (by omega),if_neg (by omega),
      e d b ⟨(j+10).toNat,by omega⟩]
    dsimp;omega
  simp only [init,row,show j≠ -9 by omega]
  split
  · simp [show j< -10 by omega]
  simp

theorem Ready.program (h : Ready x r d b n) (le : i≤n) :
    let y := frame x (duration i)
    let z := frame y 16
    Bank.read y=(amount d b+delta r*i)%8 ∧
    frame y 11 0=decide (i=n) ∧
    value z=(value y+if i=n then 0 else 3)%4 ∧
    wire z=(decide (value z=0) ^^ r) := by
  obtain ⟨u,g,t,k⟩ := h.advance le
  have s := t.1.probe.2
  have w := t.low.write
  simp only [Bool.false_xor,show n-i=0 ↔ i=n by omega] at s w
  refine ⟨t.read.trans k,s,?_,by rw [wire.zero,t.control]⟩
  rw [t.low.read,w]
  split
  · rename_i eq
    rw [decide_eq_true eq,turn,if_pos rfl,Nat.add_zero,Nat.mod_eq_of_lt u.isLt]
  rename_i ne
  rw [decide_eq_false ne]
  rfl

theorem Ready.reverse (h : Ready x r d b (n+1)) :
    let z := frame x 16
    let y := flip z (-9)
    wire y=(!wire z) ∧
    Ready (frame y 64624) (!r) (digit z) (!(update z)) n := by
  let z := frame x 16
  let y := flip z (-9)
  have a := h.retain (y:=y) (fun _ lo => if_neg (by omega))
  have m : digit y=digit z := by
    apply Fin.ext
    change value y=value z
    simp [y,flip,value]
  have c : Bank.control y=(!Bank.control z) := by simp [Bank.control,y,flip]
  have q : wire y=(!wire z) := by
    have v : value y=value z := congrArg Fin.val m
    rw [wire.zero,wire.zero,c,v]
    cases Bank.control z <;> cases decide (value z=0) <;> decide
  have g : update y=(!update z) := by
    rw [update,update,q,show y (-10)=z (-10) from if_neg (by decide)]
    cases z (-10) <;> cases wire z <;> decide
  have v : Bank.control z=r := h.control
  rw [m,c,v,g] at a
  exact ⟨q,a⟩

theorem wire.flip (z : Row) :
    wire (Bank.flip z (-7))≠wire z ↔ z (-8)=false := by
  rw [wire,wire,Rotor.tick,Rotor.tick,
    show (-9:Int)+1= -8 by decide,show (-9:Int)+2= -7 by decide]
  simp only [Bank.flip,if_neg (by decide : (-9:Int)≠ -7),
    if_neg (by decide : (-8:Int)≠ -7),if_pos rfl]
  cases z (-9) <;> cases z (-8) <;> cases z (-7) <;> decide

theorem Ready.lowFlip (h : Ready x r d b (n+1)) :
    let z := frame x 16
    let y := flip z (-7)
    let later := frame y 64624
    Ready later r (digit y) (update y) n ∧
    (wire y≠wire z ↔ z (-8)=false) ∧
    (later (-10)≠frame x 64640 (-10) ↔ z (-8)=false) := by
  let z := frame x 16
  let y := flip z (-7)
  have a := h.retain (y:=y) (fun _ lo => if_neg (by omega))
  have c : Bank.control y=r := by
    rw [Bank.control,show y (-9)=z (-9) from if_neg (by decide)]
    exact h.control
  rw [c] at a
  have q : wire y≠wire z ↔ z (-8)=false := wire.flip z
  have eq : frame x 64640 (-10)=update z := h.write.2.2.high
  refine ⟨a,q,?_⟩
  rw [a.high,eq,←q,update,update,show y (-10)=z (-10) from if_neg (by decide)]
  cases z (-10) <;> cases wire y <;> cases wire z <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
