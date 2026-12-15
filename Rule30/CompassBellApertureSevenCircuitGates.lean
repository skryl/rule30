import Rule30.CompassBellApertureSevenCircuitEcho

/-!
Three XORs per transit. The middle operation reuses a generated
control, with a simultaneous veto on its refresh. The statements
allow independent replacement of both operands in the current row.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop

def XorAt (s : Row) (i j k : Int) :=
  ∀ y : Row,(∀ p : Int,p≠i → p≠j → y p=s p) → step y k=(y i ^^ y j)

def OrAt (s : Row) (i j k : Int) :=
  ∀ y : Row,(∀ p : Int,p≠i → p≠j → y p=s p) → step y k=(y i || y j)

structure Gates (s : Row) (c : Int) (a b : Bool) : Prop where
  operand : s (c+15)=first a b
  control : s (c+17)=(!b)
  hold : s (c+18)=(a && !b)
  recoverA : XorAt s (c+15) (c+17) (c+16)
  refresh : OrAt s (c+17) (c+18) (c+17)
  kept : step s (c+17)=(!b)
  restored : XorAt (step s) (c+16) (c+17) (c+17)
  other : run s 12 (c+16)=(!a)
  recoverB : XorAt (run s 12) (c+16) (c+18) (c+17)

theorem gates {s : Row} {c : Int} {a b : Bool} (h : block s c (baseline a b)) :
    Gates s c a b := by
  have raw :
      let x := baseline a b
      x.testBit 14=first a b ∧ x.testBit 15=false ∧ x.testBit 16=(!b) ∧
      x.testBit 17=(a && !b) ∧ (onward x 1).testBit 16=(!b) ∧
      (onward x 1).testBit 17=false ∧
      (onward x 12).testBit 15=(!a) ∧ (onward x 12).testBit 16=false := by
    cases a <;> cases b <;> decide +kernel
  obtain ⟨u,v,w,x,y,z,m,t⟩ := raw
  have f (i : Nat) (p : i<30) : s (c+↑(i+1:Nat))=(baseline a b).testBit i := by
    rw [show c+↑(i+1:Nat)=c+1+↑i by omega];exact h _ p
  have g (n i : Nat) (p : n≤i) (q : i+n<30) :
      run s n (c+↑(i+1:Nat))=(onward (baseline a b) n).testBit i := by
    rw [show c+↑(i+1:Nat)=c+1+↑i by omega];exact interior h _ _ p q
  have zero1 : s (c+16)=false := (f 15 (by decide)).trans v
  have zero2 : step s (c+18)=false := (g 1 17 (by decide) (by decide)).trans z
  have zero3 : run s 12 (c+17)=false := (g 12 16 (by decide) (by decide)).trans t
  refine ⟨(f 14 (by decide)).trans u,(f 16 (by decide)).trans w,(f 17 (by decide)).trans x,
    ?_,?_,(g 1 16 (by decide) (by decide)).trans y,?_,
    (g 12 15 (by decide) (by decide)).trans m,?_⟩
  · intro r e
    rw [step,localRule,e (c+16) (by omega) (by omega),zero1,Bool.false_or,
      show c+16-1=c+15 by omega,show c+16+1=c+17 by omega]
  · intro r e
    rw [step,localRule,show c+17-1=c+16 by omega,e (c+16) (by omega) (by omega),
      zero1,Bool.false_xor,show c+17+1=c+18 by omega]
  · intro r e
    rw [step,localRule,show c+17+1=c+18 by omega,e (c+18) (by omega) (by omega),
      zero2,Bool.or_false,show c+17-1=c+16 by omega]
  intro r e
  rw [step,localRule,e (c+17) (by omega) (by omega),zero3,Bool.false_or,
    show c+17-1=c+16 by omega,show c+17+1=c+18 by omega]

theorem Gates.branch {s : Row} {c : Int} {a b : Bool} (h : Gates s c a b) (f : Bool) :
    step (change s (c+17) f) (c+16)=(a ^^ f) ∧
    step (change s (c+17) f) (c+17)=((!b) ^^ (f && !(a && !b))) := by
  have x := h.recoverA (change s (c+17) f) (by
    intro p _ v;cases f <;> simp [change,flip,v])
  have y := h.refresh (change s (c+17) f) (by
    intro p v _;cases f <;> simp [change,flip,v])
  rw [x,y]
  cases f <;> simp [change,flip,show c+15≠c+17 by omega,show c+18≠c+17 by omega,
    h.operand,h.control,h.hold,first] <;> cases a <;> cases b <;> decide

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
