import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicClock

/-!
The mux and its NAND consumer accept positive operand cells at launch,
with every higher eastern cell free. For the NAND launch just one
input site changes per argument. When the second argument is high,
flipping the first changes exactly the feedback cell among the eight
inputs to the NAND command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 9600
set_option maxHeartbeats 6200000

theorem loadMux (a b c : Bool) (u : Nat) :
    let w := input a b c u
    pin w 2 0=a ∧ pin w 2 4=b ∧ pin w 2 6=c ∧ pin w 3 0=choose a b c := by
  let w := input a b c u
  have h (i : Nat) : pin w 2 i=(prepare w).testBit i := by
    rw [field,show 2=6*0+2 by decide,front];rfl
  obtain ⟨p,q,r⟩ := access a b c u
  refine ⟨(h 0).trans p,(h 4).trans q,(h 6).trans r,?_⟩
  have t : pin w 3 0=choose (pin w 2 0) (pin w 2 4) (pin w 2 6) := mux w 0
  rw [h,h,h,p,q,r] at t
  exact t

def bits (c d : Bool) := 3285+32*c.toNat+4096*d.toNat
def packet (c d : Bool) (u : Nat) := join 1 29 (bits c d) u

theorem sites (c d : Bool) (u i : Nat) :
    row (packet c d u) (↑i)=
      if i=5 then c else if i=12 then d else row (packet false false u) (↑i) := by
  have e (w : Nat) : row w (↑i)=w.testBit i := by
    have h := field w 0 i
    simp only [pin,Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.sub_zero,Int.zero_add] at h
    exact h
  rw [e,e,packet,packet]
  by_cases l : i<29
  · rw [fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have m : ∀c d,∀j : Fin 29,(bits c d).testBit j.val=
        if j.val=5 then c else if j.val=12 then d else (bits false false).testBit j.val := by
      decide +kernel
    exact m c d ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

def sample : Bool → Bool → Nat
  | false,false => 86
  | true,false => 159
  | false,true => 182
  | true,true => 183

theorem present (c d : Bool) (u : Nat) :
    let w := packet c d u
    pin w 2 0=true ∧ pin w 2 4=true ∧ pin w 2 6=c ∧ pin w 3 5=d ∧
    ∀i<8,pin w 3 i=(sample c d).testBit i := by
  have first : ∀c d,let w := prepare (bits c d)
    w.testBit 0=true ∧ w.testBit 4=true ∧ w.testBit 6=c := by decide +kernel
  have second : ∀c d,let w := selected (bits c d)
    w.testBit 5=d ∧ ∀i : Fin 8,w.testBit i.val=(sample c d).testBit i.val := by decide +kernel
  have f : SameLow 15 (prepare (packet c d u)) (prepare (bits c d)) :=
    stepLocal four (stepLocal three (fixPrefix _ _ _))
  have g : SameLow 8 (selected (packet c d u)) (selected (bits c d)) := stepLocal six f
  have h (i : Nat) : pin (packet c d u) 2 i=(prepare (packet c d u)).testBit i := by
    rw [field,show 2=6*0+2 from rfl,front];rfl
  have t (i : Nat) : pin (packet c d u) 3 i=(selected (packet c d u)).testBit i := by
    rw [field,show 3=6*0+3 from rfl,rear];rfl
  obtain ⟨a,b,l⟩ := first c d
  obtain ⟨r,s⟩ := second c d
  exact ⟨(h 0).trans ((f 0 (by decide)).trans a),(h 4).trans ((f 4 (by decide)).trans b),
    (h 6).trans ((f 6 (by decide)).trans l),(t 5).trans ((g 5 (by decide)).trans r),
    fun i hi => (t i).trans ((g i hi).trans (s ⟨i,hi⟩))⟩

theorem nested (c d : Bool) (u : Nat) :
    let w := packet c d u
    pin w 3 0=c ∧ pin w 3 2=true ∧ pin w 3 5=d ∧ pin w 4 0=nand c d := by
  obtain ⟨a,b,r,s,_⟩ := present c d u
  obtain ⟨j,k,t⟩ := feed (packet c d u) 0 a b
  exact ⟨k.trans r,j,s,t.trans (by rw [r,s])⟩

theorem isolated (u : Nat) (i : Nat) (l : i<8) :
    pin (packet true true u) 3 i=
      if i=0 then !pin (packet false true u) 3 i else pin (packet false true u) 3 i := by
  have f (c : Bool) := (present c true u).2.2.2.2 i l
  rw [f,f]
  exact (by decide +kernel : ∀i : Fin 8,(sample true true).testBit i.val=
    if i.val=0 then !(sample false true).testBit i.val else (sample false true).testBit i.val) ⟨i,l⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
