import Rule30.DoubleTapeDispatchFill

/-! Two independently testable physical controls. Each eight-tick
write returns to the address used to start the next operation.
The two carries appear together after nineteen ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def lamp (q p : Bool) := evolve (packet q p) 7
def leftBit (q p : Bool) := (!q) && p
def rightBit (q p : Bool) := q && p

def first (y : Row) (j : Int) := y (j+261)
def second (y : Row) (j : Int) := !y (j+274)
def enableA (y : Row) (j : Int) := y (j+247)
def enableB (y : Row) (j : Int) := !y (j+262)
def carryA (y : Row) (j : Int) := frame y 19 (j+223)
def carryB (y : Row) (j : Int) := !frame y 19 (j+252)

def set (y : Row) (j : Int) (u v : Bool) :=
  Direction.Cascade.force (Direction.Cascade.force y (j+247) u) (j+262) (!v)

def Written (y : Row) (j : Int) (a b u v : Bool) :=
  first y j=a ∧ second y j=b ∧ enableA y j=u ∧ enableB y j=v ∧
    first (frame y 8) (j-16)=(a ^^ u) ∧ second (frame y 8) (j-16)=(b ^^ v) ∧
    carryA y j=(a && u) ∧ carryB y j=(b && v)

def Dual (y : Row) (j : Int) (q p : Bool) :=
  Written y j (leftBit q p) (rightBit q p) (!q) q ∧
  ∀ u v, Written (set y j u v) j (leftBit q p) (rightBit q p) u v

def opening (x : Row) (k : Nat) := frame x (8*k+7)

variable {x y : Row} {j : Int} {q p a b u v : Bool} {k : Nat}

theorem Written.arithmetic (h : Written y j a b u v) :
    (first (frame y 8) (j-16)).toNat+2*(carryA y j).toNat=
      (first y j).toNat+(enableA y j).toNat ∧
    (second (frame y 8) (j-16)).toNat+2*(carryB y j).toNat=
      (second y j).toNat+(enableB y j).toNat := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := h
  rw [a,b,c,d,e,f,g,h]
  exact (show ∀ a b u v : Bool,
    (a ^^ u).toNat+2*(a && u).toNat=a.toNat+u.toNat ∧
    (b ^^ v).toNat+2*(b && v).toNat=b.toNat+v.toNat by decide) _ _ _ _

theorem set.outside (y : Row) (j : Int) (u v : Bool) (r : Int) (ha : r≠j+247) (hb : r≠j+262) :
    set y j u v r=y r := by
  rw [set,Direction.Cascade.force,if_neg hb,Direction.Cascade.force,if_neg ha]

def patched (q p u v : Bool) :=
  lamp q p ^^^ (if u==(!q) then 0 else 2^247) ^^^ (if v==q then 0 else 2^262)

private theorem table (q p u v : Bool) :
    let z := patched q p u v
    let a := leftBit q p
    let b := rightBit q p
    z.testBit 261=a ∧ (!z.testBit 274)=b ∧ z.testBit 247=u ∧ (!z.testBit 262)=v ∧
    (evolve z 8).testBit 245=(a ^^ u) ∧ (!(evolve z 8).testBit 258)=(b ^^ v) ∧
    (evolve z 19).testBit 223=(a && u) ∧ (!(evolve z 19).testBit 252)=(b && v) := by
  decide +revert +kernel

private theorem output (h : Fits y j 291 (patched q p u v)) :
    Written y j (leftBit q p) (rightBit q p) u v := by
  obtain ⟨a,b,c,d,e,f,g,h'⟩ := table q p u v
  refine ⟨(h 261 (by decide)).trans a,?_,(h 247 (by decide)).trans c,?_,?_,?_,?_,?_⟩
  · exact (congrArg Bool.not (h 274 (by decide))).trans b
  · exact (congrArg Bool.not (h 262 (by decide))).trans d
  · rw [first,show j-16+261=j+245 by omega]
    exact (read h 8 245 (by decide)).trans e
  · rw [second,show j-16+274=j+258 by omega]
    exact (congrArg Bool.not (read h 8 258 (by decide))).trans f
  · exact (read h 19 223 (by decide)).trans g
  exact (congrArg Bool.not (read h 19 252 (by decide))).trans h'

theorem set.fits (h : Fits y j 291 (lamp q p)) (u v : Bool) :
    Fits (set y j u v) j 291 (patched q p u v) := by
  intro i hi
  by_cases ha : i=247
  · subst i
    rw [show j+↑(247:Nat)=j+247 by omega,set,Direction.Cascade.force,if_neg (by omega),
      Direction.Cascade.force,if_pos rfl]
    exact (table q p u v).2.2.1.symm
  by_cases hb : i=262
  · subst i
    rw [show j+↑(262:Nat)=j+262 by omega,set,Direction.Cascade.force,if_pos rfl]
    exact (congrArg Bool.not (table q p u v).2.2.2.1.symm).trans (Bool.not_not _)
  rw [set.outside _ _ _ _ _ (by omega) (by omega),h i hi,patched,Nat.testBit_xor,Nat.testBit_xor]
  split <;> split <;> (try simp only [Nat.testBit_two_pow]) <;> simp [Ne.symm ha,Ne.symm hb]

theorem controls (h : Fits y j 291 (lamp q p)) : Dual y j q p := by
  refine ⟨output ?_,fun u v => output (set.fits h u v)⟩
  simpa only [patched,beq_self_eq_true,if_true,Nat.xor_zero] using h

theorem deck.present (h : deck x j k q p) : Fits (opening x k) (edge j k) 291 (lamp q p) := by
  intro i hi
  rw [opening,Ruler.add]
  exact read h.2 7 i (by omega)

theorem deck.gates (h : deck x j k q p) : Dual (opening x k) (edge j k) q p :=
  controls h.present

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
