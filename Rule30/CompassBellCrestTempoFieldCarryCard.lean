import Rule30.CompassBellCrestTempoFieldCarryMove

/-! One card. The programmer specifies just a table number and
a fresh operand. The previous register selects the next date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below)

structure Card where
  op : Op
  fresh : Bool
  deriving DecidableEq

def Card.output (c : Card) (a : Bool) := test c.op a c.fresh
def Card.changed (c : Card) (a e f : Bool) := test c.op (a ^^ e) (c.fresh ^^ f)

def plug (j : Int) (c : Card) (y : Row) : Row := fun i =>
  if i<j-1111 then wire (j-1182) y 71 i
  else (mask c.op c.fresh).testBit (i-(j-1111)).toNat
def prepare (j : Int) (c : Card) (y : Row) := push j c.fresh 1100 (plug j c y)
def State (x : Row) (j : Int) (a : Bool) (y : Row) := x j=a ∧ Below x j y

def trial (x : Row) (j : Int) (a e f : Bool) :=
  run (next (run x 1100) (j-1182) a e f) (568-delay a)

variable {x y : Row} {j : Int} {a b : Bool} {c : Card}

theorem prepare.shield (j : Int) (c : Card) (y : Row) : prepare j c y (j-1)=false :=
  Carry.shield _ _ 1099 _

theorem date (a : Bool) : delay a=1 ∨ delay a=3 := by cases a <;> decide

theorem ordinary (x : Row) (j : Int) (a : Bool) : trial x j a false false=run x 1668 := by
  have u := date a
  simp only [trial,next,first,Duo.mark,Bool.false_eq_true,↓reduceIte,←run_add]
  rw [show 1100+delay a+(568-delay a)=1668 by omega]

theorem State.arrive (h : State x j a (prepare j c y)) :
    Below (run x 1100) (j-1100) (plug j c y) ∧
    Strip (run x 1100) (j-1100) 488 (image a c.fresh) :=
  arrival h.1 h.2

theorem State.contacts (h : State x j a (prepare j c y)) :
    Contacts (run x 1100) (j-1100) a c.fresh :=
  Carry.contacts h.arrive.2

theorem State.stage (h : State x j a (prepare j c y)) :
    Stage (run x 1100) (j-1182) y 71 (strip c.op a c.fresh) := by
  obtain ⟨f,w⟩ := h.arrive
  constructor
  · intro i hi
    rw [f i (by omega),plug,if_pos (by omega)]
  have l : Strip (run x 1100) (j-1100-↑(11:Nat)) 11 (mask c.op c.fresh) := by
    intro i hi
    rw [f _ (by omega),plug,if_neg (by omega),
      show (j-1100-↑(11:Nat)+↑i-(j-1111)).toNat=i by omega]
  have r := Rule30.HiddenTile.Pace.join (l:=11) l w (short _ _)
  rw [show j-1100-↑(11:Nat)=j-1182+↑(71:Nat) by omega] at r
  exact r

theorem State.cells (h : State x j a (prepare j c y)) (e : Bool) :
    run x 1100 (j-1063)=(!a) ∧
    run (Duo.mark (run x 1100) (j-1063) e) (delay a) (j-1067+↑(delay a))=c.fresh := by
  have g := h.contacts.2.2.1
  rw [firstTap,window,show j-1100+23+14+↑(0:Nat)=j-1063 by omega,run] at g
  have r := h.stage.raw e
  rw [first,show j-1182+119=j-1063 by omega,show j-1182+115=j-1067 by omega] at r
  exact ⟨g,r⟩

theorem State.output (h : State x j a (prepare j c y)) (m : y (j-1182)=false) (e f : Bool) :
    State (trial x j a e f) (j-1181) (c.changed a e f) y := by
  obtain ⟨u,v,r⟩ := h.stage.finish e f
  rw [show j-1182+1=j-1181 by omega] at r
  exact ⟨r,fun i hi => by
    by_cases e : i<j-1182
    · exact u _ e
    rw [show i=j-1182 by omega,m]
    exact v⟩

theorem State.advance (h : State x j a (prepare j c y)) (m : y (j-1182)=false) :
    State (run x 1668) (j-1181) (c.output a) y := by
  have u := h.output m false false
  rwa [ordinary,Card.changed,Bool.xor_false,Bool.xor_false] at u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
