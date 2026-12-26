import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicClock

/-!
The selectors are active on a single launch with a blank east.
All eight combinations at the multiplexer and all eight triples
of enable, previous output and operand at the next gate occur
after the first full cycle. Two later visits agree on seven of
the eight command inputs, with only the feedback bit different.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 36000000

def muxVisit : Bool → Bool → Bool → Nat
  | false,false,false => 13
  | true,false,false => 16
  | false,true,false => 26
  | true,true,false => 3
  | false,false,true => 15
  | true,false,true => 2
  | false,true,true => 1
  | true,true,true => 14

def useVisit : Bool → Bool → Bool → Nat
  | false,false,false => 16
  | true,false,false => 1
  | false,true,false => 2
  | true,true,false => 20
  | false,false,true => 3
  | true,false,true => 13
  | false,true,true => 6
  | true,true,true => 14

theorem firstTable : ∀a b c,
    let k := muxVisit a b c
    let w := prepare (register 0 k)
    0<k ∧ k≤26 ∧ w.testBit 0=a ∧ w.testBit 4=b ∧ w.testBit 6=c := by
  decide +kernel

theorem secondTable : ∀a b c,
    let k := useVisit a b c
    let w := selected (register 0 k)
    0<k ∧ k≤20 ∧ w.testBit 0=a ∧ w.testBit 5=b ∧ w.testBit 2=c := by
  decide +kernel

theorem allMux (a b c : Bool) :
    ∃k : Nat,0<k ∧ k≤26 ∧ pin 0 (6*k+2) 0=a ∧ pin 0 (6*k+2) 4=b ∧
      pin 0 (6*k+2) 6=c ∧ pin 0 (6*k+3) 0=choose a b c := by
  let k := muxVisit a b c
  obtain ⟨l,t,r,s,v⟩ := firstTable a b c
  refine ⟨k,l,t,?_⟩
  rw [mux]
  simp only [field,front,k,r,s,v,and_self]

theorem allModes (a b c : Bool) :
    ∃k : Nat,0<k ∧ k≤20 ∧ pin 0 (6*k+3) 0=a ∧ pin 0 (6*k+3) 5=b ∧
      pin 0 (6*k+3) 2=c := by
  refine ⟨useVisit a b c,?_⟩
  simp only [field,rear]
  exact secondTable a b c

theorem allNand (a b : Bool) :
    ∃k : Nat,0<k ∧ k≤20 ∧ pin 0 (6*k+3) 0=a ∧ pin 0 (6*k+3) 5=b ∧
      pin 0 (6*k+3) 2=true ∧ pin 0 (6*k+4) 0=nand a b := by
  obtain ⟨k,l,t,p,q,r⟩ := allModes a b true
  exact ⟨k,l,t,p,q,r,by rw [enabled 0 k r,p,q]⟩

theorem byte (w k : Nat) :
    word (Rule30.run (row w) (8*(6*k+3))) (0-↑(6*k+3:Nat)) 8=
      selected (register w k)%256 := by
  rw [←rear]
  exact strip (Loop.schedule code w _).2.1

theorem singleChange :
    word (Rule30.run (row 0) 2904) (-363) 8=182 ∧
    word (Rule30.run (row 0) 696) (-87) 8=183 ∧
    Rule30.run (row 0) 2912 (-364)=true ∧ Rule30.run (row 0) 704 (-88)=false := by
  have e : selected (register 0 60)%256=182 := by decide +kernel
  have h : selected (register 0 14)%256=183 := by decide +kernel
  have go (k : Nat) : pin 0 (6*k+4) 0=call six (selected (register 0 k)%256) := by
    rw [←rear]
    exact answer 0 k 3
  exact ⟨(byte 0 60).trans e,(byte 0 14).trans h,
    (go 60).trans (by rw [e];rfl),(go 14).trans (by rw [h];rfl)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
