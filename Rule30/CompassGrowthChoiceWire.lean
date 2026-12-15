import Rule30.CompassGrowthChoiceTest

/-!
The first Y-zero pulse sets the selector for the second decision.
One altered write restores the earlier choice at every ray on or
above the selector. No claim about the whole edited orbit is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame add)
open Pulse (Path travel)

variable (d : Deck)

def written (j : Nat) := frame (examine d j false) (d.gain j+1)
def rest (j : Nat) := d.period (j+1)-(d.gain j+1)
def edited (j : Nat) :=
  frame (replace (written d j) (d.tap (j+1)) true) (rest d j)

theorem timing (j : Nat) :
    0<rest d j ∧ frame (written d j) (rest d j)=examine d j true := by
  have a := d.gap j
  have b := (d.bounds (j+1)).2.2
  have c := (d.bounds j).2.1
  have z := (d.bounds j).1
  refine ⟨by unfold rest;omega,?_⟩
  rw [written,←add,examine,examine,check,check,returning,returning,Deck.row,Deck.row,←add]
  simp [Deck.time,Deck.base,rest]
  apply congrArg (frame d.tape.e.seed)
  omega

/-- At a test the same marker reaches the next tap one tick after
the end of the possible growth interval. -/
theorem travel_time (j : Nat) :
    travel (d.tap (j+1)) (d.tip (d.finish j))=d.gain j+1 := by
  have u : d.tip (d.finish (j+1))=d.tap (j+1)+1 ∨
      d.tip (d.finish (j+1))=d.tap (j+1)+2 := (d.tape.deeper (j+1)).positions
  have a := d.gap j
  unfold travel Deck.tip at *
  omega

/-- Remove only the two copies of the first Y-zero marker. This
suppresses both the old tap's immediate write and the lower write. -/
theorem feed (j : Nat) :
    let x := examine d j false
    let y := Pulse.Socket.replace x (d.tip (d.finish j)) false
    let r := d.tap (j+1)
    x (d.tap j+2)=true ∧ y (d.tap j+2)=false ∧
      frame x 1 (d.tap j)=true ∧ frame y 1 (d.tap j)=false ∧
      written d j r=false ∧ frame y (d.gain j+1) r=true := by
  let x := examine d j false
  let w := d.tip (d.finish j)
  let r := d.tap j
  let y := Pulse.Socket.replace x w false
  obtain ⟨a,b,c,_,f⟩ := exposed d j false
  have u : w=r+1 ∨ w=r+2 := (d.tape.deeper j).positions
  have top : x r=false := a
  have flag : y (r+2)=false := by
    unfold y
    rcases u with g|g <;> simp [Pulse.Socket.replace,g,show r+2=r+1+1 by omega]
  have low : y r=false := by
    unfold y
    rw [Pulse.Socket.replace,if_neg (by omega),top]
  have side : y (r+1)=false := by
    unfold y
    rw [Pulse.Socket.replace]
    split
    · rfl
    have v : d.tap (j+1)<r := d.tape.decreasing (Nat.lt_succ_self _)
    exact f.gap _ (by omega) (by change r+1<w;omega)
  have pulse : frame x 1 r=true := by
    have t : x (r+2)=true := b
    rw [Pulse.update,Ruler.origin,t,top];simp
  have quiet : frame y 1 r=false := by rw [Pulse.update,Ruler.origin,flag,side,low];rfl
  have next := f.send
  rw [travel_time,c] at next
  have other := f.diagnostic
  rw [travel_time,next] at other
  exact ⟨b,flag,pulse,quiet,next,other⟩

/-- The ordinary write of 0 controls the next selection. Replacing
it with 1 gives the same entire upper part as at the first decision. -/
theorem restored (j : Nat) :
    let r := d.tap (j+1)
    written d j r=false ∧ examine d j true r=written d j r ∧
      ∀ i≥r, edited d j i=examine d j false i := by
  let r := d.tap (j+1)
  have a := (feed d j).2.2.2.2.1
  have b : examine d j true r=written d j r :=
    ((exposed d j true).2.2.1).trans a.symm
  have t := (timing d j).2
  obtain ⟨u,f⟩ := Path.reuse (show frame (written d j) (rest d j) r=written d j r
    by rw [t,b]) (y:=replace (written d j) r true)
    (by intro i hi;rw [replace,if_neg (by omega)])
  rw [t] at f
  refine ⟨a,b,?_⟩
  intro i hi
  by_cases e : i=r
  · rw [e]
    exact u.trans ((show replace (written d j) r true r=true by simp [replace]).trans
      (exposed d j false).2.2.1.symm)
  have g : r<i := by change r≤i at hi;omega
  exact (f i g).trans ((separated d j).2 i g).symm

theorem alternate (j : Nat) :
    let y := edited d j
    let r := d.tap (j+1)
    y r=true ∧ hit d j (j+1) y ∧ address d j false y=j ∧
      action d j false (d.total j) 0 y=(j,true,d.total j,0) ∧
      delay d j false (d.finish j) y>1 := by
  let r := d.tap (j+1)
  let y := edited d j
  obtain ⟨a,b,c,_,p⟩ := exposed d j false
  have f := (restored d j).2.2
  have sel : y r=true := (f r (Int.le_refl _)).trans c
  have e := p.order
  have q : Path y (d.tap (j+1)) (d.tip (d.finish j)) true :=
    ⟨e,(f _ (by omega)).trans p.first,(f _ (by omega)).trans p.second,
      fun i l h => (f _ (by omega)).trans (p.gap _ l h)⟩
  have active : address d j false y=j := by
    change y (d.tap (j+1))=true at sel
    simp [address,sel]
  have u : y (d.tap j+2)=true :=
    (f _ (by have : d.tap (j+1)<d.tap j := d.tape.decreasing (Nat.lt_succ_self j);omega)).trans b
  refine ⟨sel,(stop_iff d q).mpr sel,active,?_,?_⟩
  · change y (d.tap (j+1))=true at sel
    change action d j false (d.total j) 0 y=_
    simp [action,sel]
  change delay d j false (d.finish j) y>1
  simp only [delay,active,u,if_true]
  have := d.bounds j
  omega

/-- Whenever a growth tick is available the two choices change a
physical XOR as well as the computed address, delay and update. -/
theorem response {j : Nat} (g : 0<d.gain j) :
    let x := examine d j true
    let y := edited d j
    let r := d.tap (j+1)
    address d j false x=j+1 ∧ delay d j false (d.finish j) x=1 ∧
      action d j false (d.total j) 0 x=(j,false,d.total j+1,0) ∧
      frame x 1 (r-1)=x (r-1) ∧ frame y 1 (r-1)=(!y (r-1)) := by
  let r := d.tap (j+1)
  let x := examine d j true
  let y := edited d j
  have a : x r=false := (exposed d j true).2.2.1
  have b : y r=true := (alternate d j).1
  have p := (exposed d j true).2.2.2.2
  have u : r+2<d.tip (d.finish j) := by
    have v : d.tip (d.finish (j+1))=r+1 ∨ d.tip (d.finish (j+1))=r+2 :=
      (d.tape.deeper (j+1)).positions
    have h := d.gap j
    unfold Deck.tip at *
    omega
  have f : x (r+1)=false := p.gap _ (by unfold r;omega) (by omega)
  have e : x (r+2)=false := p.gap _ (by unfold r;omega) u
  have v : y (r+1)=false := ((restored d j).2.2 _ (by unfold r;omega)).trans
    (((separated d j).2 _ (by unfold r;omega)).trans f)
  have t : address d j false x=j+1 := (exposed d j true).2.2.2.1
  refine ⟨t,?_,?_,?_,?_⟩
  · change delay d j false (d.finish j) x=1
    unfold r at e
    simp [delay,t,e]
  · change action d j false (d.total j) 0 x=_
    have less : d.total j<d.total (j+1) := by unfold Deck.gain at g;omega
    unfold r at a
    simp [action,a,Deck.command,less]
  · change frame x 1 (r-1)=x (r-1)
    rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,show r-1+2=r+1 by omega,f,a];simp
  change frame y 1 (r-1)=(!y (r-1))
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,show r-1+2=r+1 by omega,v,b];simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
