import Rule30.LampStopBorrowToggleContactOctetFieldRollPath

/-!
Releasing the last bit for arbitrary input. The first twelve
cells needed at entry are supplied by the physical NOR board,
including the three fresh sites from the western continuation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8500

def Data.swap (p : Data) (d : Bool) := { p with z:=p.z ^^ d }

private theorem line : ∀x y b l h z : Bool,∀i : Fin 12,
    let p : Data := ⟨x,y,b,l,h,z⟩
    p.bits.testBit i.val=[z,h,l,b,true,true,p.gate,x ^^ y,y,true,true,false][i.val]! := by
  decide +kernel

private theorem altered : ∀x y b l h z d : Bool,∀i : Fin 12,
    let p : Data := ⟨x,y,b,l,h,z⟩
    (p.swap d).bits.testBit i.val=(p.bits.testBit i.val ^^ (d && decide (i.val=0))) := by
  decide +kernel

variable {v w : Row} {p : Data}

theorem Fits.line (g : Fits v p) (i : Nat) (l : i<12) :
    v (-3+↑i)=[p.z,p.h,p.l,p.b,true,true,p.gate,p.x ^^ p.y,p.y,true,true,false][i]! := by
  rw [←g.2 _ l]
  exact Roll.line p.x p.y p.b p.l p.h p.z ⟨i,l⟩

theorem Fits.swap (g : Fits v p) (d : Bool) :
    Fits (change v (-3) d) (p.swap d) := by
  constructor
  · intro i l
    rw [change]
    split
    · rw [HiddenTile.Relay.put,if_neg (by omega),g.1 _ l]
    exact g.1 i l
  intro i l
  have a : (p.swap d).bits.testBit i=(p.bits.testBit i ^^ (d && decide (i=0))) :=
    altered p.x p.y p.b p.l p.h p.z d ⟨i,l⟩
  rw [a,g.2 i l]
  by_cases e : i=0
  · subst i
    cases d <;> simp [change,HiddenTile.Relay.put]
  cases d <;> simp [change,HiddenTile.Relay.put,e,show -3+↑i≠(-3:Int) by omega]

theorem Fits.side (g : Fits v p) (e : ∀i,-3≤i → w i=v i) : Fits w p := by
  refine ⟨fun i l=>(e _ (by omega)).trans (g.1 i l),?_⟩
  intro i l
  rw [e _ (by omega),g.2 _ l]

private theorem restore (p : Data) : p.clean.next.swap p.z=p.next := by
  cases p with
  | mk x y b l h z => revert x y b l h z;decide +kernel

private theorem undo (v : Row) (d : Bool) (t : Nat) (i : Int) (l : -3≤i) :
    frame v t i=change (frame (change v (-3) d) t) (-3) d i := by
  cases d
  · rfl
  let u := change v (-3) true
  have r : Rightmost u v (-3) := by
    constructor
    · simp [u,change,HiddenTile.Relay.put]
    intro j m
    simp [u,change,HiddenTile.Relay.put,show j≠-3 by omega]
  have a := Ruler.front r t
  by_cases q : i= -3
  · subst i
    change frame v t (-3)=change (frame u t) (-3) true (-3)
    simp only [change,if_true,HiddenTile.Relay.put]
    exact (by decide : ∀a b : Bool,a≠b → b= !a) _ _ a.1
  change frame v t i=change (frame u t) (-3) true i
  rw [change,if_pos rfl,HiddenTile.Relay.put,if_neg q,a.2 _ (by omega)]

theorem Fits.next (g : Fits v p) : Fits (frame v cycle) p.next := by
  have h := g.swap p.z
  rw [show p.swap p.z=p.clean by simp [Data.swap,Data.clean]] at h
  have e := (cleared h).swap p.z
  rw [restore] at e
  exact e.side (undo v p.z cycle)

theorem seeded : seed=true := by
  have h (i : Int) (l : 9≤i) : frame cold 1 i=source false i := by
    rw [cold,←Ruler.add,show 12287+1=12288*1 by rfl,reset _ _ _ l]
  have a : localRule (cold 9) (cold 10) (cold 11)=true := by
    have w := h 9 (by decide)
    rw [HiddenTile.advance,Ruler.origin] at w
    exact w
  have b : localRule (cold 10) (cold 11) (cold 12)=false := by
    have w := h 10 (by decide)
    rw [HiddenTile.advance,Ruler.origin] at w
    exact w
  exact (by decide : ∀x y z w : Bool,localRule x y z=true → localRule y z w=false →
    (x || y)=true) _ _ _ _ a b

def load (w : Row) (b x y : Bool) : Data :=
  ⟨x,y,b,w (-1) ^^ b,w (-2) ^^ (w (-1) || b),w (-3) ^^ (w (-2) || w (-1))⟩

theorem initial (w : Row) (b x y : Bool) : Fits (entry w b true x y) (load w b x y) := by
  have a := launchGate w b true x y
  refine ⟨a.ready,?_⟩
  let p := load w b x y
  intro i l
  have e := Roll.line p.x p.y p.b p.l p.h p.z ⟨i,l⟩
  change p.bits.testBit i=_
  rw [e]
  dsimp only
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
    i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [entry,HiddenTile.advance,Ruler.origin];rfl
  · rw [entry,HiddenTile.advance,Ruler.origin];rfl
  · rw [entry,HiddenTile.advance,Ruler.origin]
    change (_ ^^ b)=localRule _ b false
    simp [localRule]
    rfl
  · exact a.data.symm
  · rw [entry,HiddenTile.advance,Ruler.origin];rfl
  · rw [entry,HiddenTile.advance,Ruler.origin]
    change true=localRule false true x
    cases x <;> rfl
  · rw [show -3+↑(6:Nat)=(3:Int) by rfl,a.control]
    change (!(x || y))=answer true x y
    cases x <;> cases y <;> rfl
  · rw [entry,HiddenTile.advance,Ruler.origin]
    change (x ^^ y)=localRule x y false
    simp [localRule]
  · rw [entry,HiddenTile.advance,Ruler.origin]
    change y=localRule y false (!seed)
    simp [localRule,seeded]
  · exact a.pins.1.symm
  · exact a.pins.2.1.symm
  exact a.pins.2.2.symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
