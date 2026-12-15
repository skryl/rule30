import Rule30.ForwardLoomOctetGates

/-! On control 0000, the same physical cell displays both operands
on successive ticks and then their NAND. One raw wire holds the
oldest live admission. The other supplies the newer one. Each can
be independently replaced in a local intervention test. -/
namespace Rule30.ForwardLoom.Octet
open Packet (Has evolve agree)

def nine (a f : Bool) : Nat := [297,300,265,268][2*a.toNat+f.toNat]!
def seven (a f : Bool) : Nat := [119,115,79,75][2*a.toNat+f.toNat]!
def Inlet (x : Row) (j : Int) (a f : Bool) := Has x (j-4) 9 (nine a f)
def Middle (x : Row) (j : Int) (a f : Bool) := Has x (j-3) 7 (seven a f)
def put (x : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else x i
def changeInputs (x : Row) (j : Int) (u v : Bool) :=
  put (Rule30.step (put x (j+1) (!u))) (j-1) (!v)

def Contact (x : Row) (j : Int) (a f : Bool) :=
  x j=a ∧ run x 1 j=f ∧ run x 3 j=(!(a && f))

variable {x : Row} {j : Int} {p : Program} {n : Nat} {a f : Bool}

set_option maxHeartbeats 10000000

theorem cells : ∀r : Index, ∀b : Bool,mode r=0 → ∀k : Fin 9,
    (packet r b).testBit (34+k.val)=(nine (old r) (young r)).testBit k.val := by
  decide +kernel

theorem Station.inlet (g : Station x p n) (k : Nat) (h : selection x k=0) :
    Inlet (run x (10*k+70)) (port k) (pin x k) (pin x (k+5)) := by
  obtain ⟨r,b,z⟩ := (g.after (k+7)).block
  obtain ⟨e,u,v⟩ := g.fields z
  intro i l
  have w := (cells r b (e.trans h) ⟨i,l⟩).symm.trans (z (34+i) (by omega))
  rw [u,v,frame,view,show 10*(k+7)=10*k+70 by omega,
    show origin (k+7)+(0+↑(34+i:Nat))=port k-4+↑i by unfold port origin;omega] at w
  exact w

theorem Inlet.wire (h : Inlet x j a f) : x (j+1)=(!a) := by
  have e := h 5 (by decide)
  rw [show j-4+↑(5:Nat)=j+1 by omega] at e
  exact e.symm.trans ((by decide : ∀u v : Bool,(nine u v).testBit 5=(!u)) _ _)

theorem Inlet.replace (h : Inlet x j a f) (u : Bool) : Inlet (put x (j+1) (!u)) j u f := by
  have d : ∀w v z : Bool,∀k : Fin 9,(nine z v).testBit k.val=
      if k.val=5 then !z else (nine w v).testBit k.val := by decide +kernel
  intro i l
  have e := d a f u ⟨i,l⟩
  change (nine u f).testBit i=(if i=5 then !u else (nine a f).testBit i) at e
  rw [e,h i l,put]
  split <;> split <;> first | rfl | omega

theorem Inlet.next (h : Inlet x j a f) : Middle (Rule30.step x) j a f := by
  have e : agree 7 (evolve (nine a f) 1) (seven a f)=true := by cases a <;> cases f <;> decide
  have w := (Packet.Has.after h (m:=7) 1 (by decide)).replace (by decide) e
  rw [show j-4+↑(1:Nat)=j-3 by omega] at w
  exact w

theorem Middle.wire (h : Middle x j a f) : x (j-1)=(!f) := by
  have e := h 2 (by decide)
  rw [show j-3+↑(2:Nat)=j-1 by omega] at e
  exact e.symm.trans ((by decide : ∀u v : Bool,(seven u v).testBit 2=(!v)) _ _)

theorem Middle.replace (h : Middle x j a f) (v : Bool) : Middle (put x (j-1) (!v)) j a v := by
  have d : ∀w u z : Bool,∀k : Fin 7,(seven w z).testBit k.val=
      if k.val=2 then !z else (seven w u).testBit k.val := by decide +kernel
  intro i l
  have e := d a f v ⟨i,l⟩
  change (seven a v).testBit i=(if i=2 then !v else (seven a f).testBit i) at e
  rw [e,h i l,put]
  split <;> split <;> first | rfl | omega

theorem Middle.read (h : Middle x j a f) : Contact x j a f := by
  have d : (seven a f).testBit 3=a ∧ (evolve (seven a f) 1).testBit 2=f ∧
      (evolve (seven a f) 3).testBit 0=(!(a && f)) := by cases a <;> cases f <;> decide
  have e := h 3 (by decide)
  have q := Packet.Has.after h (m:=5) 1 (by decide) 2 (by decide)
  have w := Packet.Has.after h (m:=1) 3 (by decide) 0 (by decide)
  rw [d.1,show j-3+↑(3:Nat)=j by omega] at e
  rw [d.2.1,show j-3+↑(1:Nat)+↑(2:Nat)=j by omega] at q
  rw [d.2.2,show j-3+↑(3:Nat)+↑(0:Nat)=j by omega] at w
  exact ⟨e.symm,q.symm,w.symm⟩

theorem Station.nand (g : Station x p n) (k : Nat) (h : selection x k=0) :
    let j := port k
    run x (10*k+71) j=pin x k ∧ run x (10*k+72) j=pin x (k+5) ∧
      run x (10*k+74) j=(!(pin x k && pin x (k+5))) := by
  have y := (g.inlet k h).next.read
  change Contact (run x (10*k+71)) (port k) _ _ at y
  rw [Contact,←run_add,←run_add] at y
  exact y

theorem Station.test (g : Station x p n) (k : Nat) (h : selection x k=0) (u v : Bool) :
    Contact (changeInputs (run x (10*k+70)) (port k) u v) (port k) u v :=
  ((((g.inlet k h).replace u).next).replace v).read

end Rule30.ForwardLoom.Octet
