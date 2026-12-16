import Rule30.PentaTollEastStrikeGridFifoSerialWindow

/-! A literal representation of a whole growing FIFO. Its last bit is
the rightmost high of the row. Each prescribed western block advances
one finite-state sweep and extends the stored interval by that length. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Window
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 700

def Edge (x : Row) (r : Int) := ∀i,r≤i → x i=decide (i=r)

structure Tape (x : Row) (v : Word) : Prop where
  data : Slice x 0 v
  endBit : Edge x (v.length-1 : Int)

variable {x y : Row} {w v u : Word} {a : Int}

theorem Edge.travel (h : Edge x a) (n : Nat) : Edge (run x n) (a+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i l
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    simp [localRule,show i≠a+n by omega,show i+1≠a+n by omega,
      show i-1=a+n ↔ i=a+↑(n+1:Nat) by omega]

theorem Edge.unique (h : Edge x a) {b : Int} (v : Edge x b) : a=b := by
  rcases Int.lt_trichotomy a b with r|r|r
  · have := (h b (by omega)).symm.trans (v b (by omega))
    simp [show b≠a by omega] at this
  · exact r
  have := (h a (by omega)).symm.trans (v a (by omega))
  simp [show a≠b by omega] at this

theorem Tape.east (h : Tape x v) (i : Int) (l : v.length≤i) : x i=false := by
  rw [h.endBit _ (by omega),decide_eq_false (by omega)]

theorem Tape.lookup (h : Tape x v) (i : Nat) : v[i]?.getD false=x i := by
  by_cases a : i<v.length
  · rw [List.getElem?_eq_getElem a,Option.getD_some,←h.data i a,Int.zero_add]
  rw [List.getElem?_eq_none (by omega),h.east _ (by omega)]
  rfl

theorem Tape.unique (h : Tape x v) (g : Tape x w) : v=w := by
  have d := h.endBit.unique g.endBit
  apply List.ext_getElem
  · omega
  exact fun i a b => (h.data i a).symm.trans (g.data i b)

theorem Tape.tail (h : Tape x v) (n : Nat) :
    Slice x v.length (List.replicate n false) := by
  intro i l
  rw [h.east _ (by omega),List.getElem_replicate]

theorem Tape.advance (h : Tape x v) (l : Slice x (-↑w.length) w) :
    Tape (run x w.length) ((pass w).step v) := by
  have z : -↑w.length+(w.length:Int)=0 := by omega
  have a := l.join (v:=v) (by rw [z];exact h.data)
  have r := a.join (v:=List.replicate (2*w.length) false) (by
    rw [List.length_append,show -↑w.length+↑(w.length+v.length:Nat)=(v.length:Int) by omega]
    exact h.tail _)
  have s := all w.length r
  rw [z] at s
  constructor
  · rw [execute];exact s
  rw [expands,show (↑(v.length+w.length:Nat)-1:Int)=↑v.length-1+↑w.length by omega]
  exact h.endBit.travel _

theorem Tape.moves (h : Tape x w) (g : Tape (run x k) v) :
    v.length=w.length+k := by
  have := g.endBit.unique (h.endBit.travel k)
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Window
