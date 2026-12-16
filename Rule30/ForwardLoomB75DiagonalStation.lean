import Rule30.ForwardLoomB75DiagonalCommon

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Two armed rows, differing only at site 34, share both exterior
continuations and read opposite data on each of the three live states. -/

open Rule30.TrackChime.Trio (State)
open Rule30.TrackChime.Beat (Kind)

def station (y east : Row) (s : State) (b : Bool) : Row := fun j =>
  if j<0 then y j else
  if j<28 then (code (encode s)).testBit j.toNat else
  if j<34 then (36:Nat).testBit (j-28).toNat else
  if j=34 then b else
  if j<13243 then (496:Nat).testBit (j-35).toNat else east (j-13243)

theorem single (y east : Row) (s : State) (j : Int) :
    station y east s false j≠station y east s true j ↔ j=34 := by
  by_cases g : j=34
  · subst j
    simp [station]
  simp [station,g]

theorem installed (y east : Row) (s : State) (b : Bool) (l : s≠3) :
    Ready (station y east s b) y (encode s) := by
  constructor
  · intro j h
    simp [station,h]
  intro j h
  rw [Int.zero_add,station,if_neg (by omega)]
  by_cases g : j<28
  · rw [if_pos (by omega)]
    simp
  have upper := (by decide +kernel : ∀q : State,span (encode q)≤33) s
  rw [if_neg (by omega),if_pos (by omega)]
  exact (by decide +kernel : ∀q : State,∀i : Fin 33,q≠3 → 28≤i.val →
    i.val<span (encode q) →
      (code (encode q)).testBit i.val=(36:Nat).testBit (↑i.val-28:Int).toNat)
        s ⟨j,by omega⟩ l (by dsimp;omega) h

theorem prepared (y east : Row) (s : State) (b : Bool) :
    Guard (station y east s b) := by
  constructor
  · intro j l
    rw [station,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    congr 1;omega
  intro j l
  rw [station,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_pos (by omega)]
  congr 1;omega

theorem choice (y east : Row) (s : State) (b : Bool) :
    station y east s b 34=b := by simp [station]

theorem beyond (y east : Row) (s : State) (b : Bool) (j : Int) (l : 0≤j) :
    station y east s b (13243+j)=east j := by
  rw [station,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
  congr 1;omega

theorem oneTurn (p : Policy) (h : Kind) (y east : Row) (s : State) (b : Bool) (l : s≠3) :
    let x := station (slot p h y) east s b
    sample x=b ∧ live x=true ∧ Ready (run x 1048576) y (encode (p.next h s b)) := by
  have g := installed (slot p h y) east s b l
  have r := prepared (slot p h y) east s b
  have e := sharedInput g r l
  have f := sharedTurn g r l
  rw [choice] at e f
  exact ⟨e,(report g).2.trans (decide_eq_true l),f⟩

theorem first (p : Policy) (d : Nat) (east : Row) (b : Bool) :
    let x := station (control p d 0) east 0 b
    Armed p x d ∧ data x 0=b ∧ enable x 0=true ∧ reg p x d 1=p.next (mode d 0) 0 b := by
  let x := station (control p d 0) east 0 b
  have g : Armed p x d := installed _ _ _ _ (by decide)
  have r := prepared (control p d 0) east 0 b
  have e := sharedInput (loaded g 0) r (by rw [reg,scan];decide)
  change sample x=x 34 at e
  have a : data x 0=b := e.trans (choice _ _ _ _)
  have f : enable x 0=true := by
    rw [(line g 0).2,reg,scan]
    decide
  refine ⟨g,a,f,?_⟩
  change reg p x d 1=_
  rw [reg,scan,scan,a]

end Rule30.ForwardLoom.B75.Diagonal
