import Rule30.DoubleTapeProbeDriveOctet

/-! The direction pin can be set at any boundary without changing
the register, including after a previous operation. Both slower
modes use the same three data readings and the same decoder. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
set_option Elab.async false

def install (m : Mode) (b : Bool) (d : Digit) (y : Row) : Row := fun j =>
  if j< -6 then y j else (input m b d).testBit (j+6).toNat
def request (x : Row) (b : Bool) : Row := fun j => if j= -1 then !b else x j

def read (x : Row) (m : Mode) : Nat :=
  let r := view x 0
  let mask := if m=fast then r.c && !r.d else r.c ^^ r.d
  r.value+4*(x (-6) ^^ mask).toNat

variable {x : Row} {m : Mode} {b : Bool} {d : Digit}

theorem install.ready (m : Mode) (b : Bool) (d : Digit) (y : Row) :
    Ready (install m b d y) m b d := by
  intro i
  rw [install,if_neg (by omega),show ((-6:Int)+↑i+6).toNat=i by omega]

theorem install.east (m : Mode) (b : Bool) (d : Digit) (y : Row) (j : Int) (l : 22<j) :
    install m b d y j=false := by
  rw [install,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    ((show ∀ m b d, input m b d<2^29 by decide +kernel) m b d)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Ready.pin (a : Ready x m b d) : x (-1)= !b :=
  (a 5).trans ((show ∀ m b d, (input m b d).testBit 5= !b by decide +kernel) m b d)

theorem Ready.select (a : Ready x m b d) (v : Bool) : Ready (request x v) m v d := by
  intro i
  by_cases e : i=5
  · subst i
    rw [request,if_pos (by decide)]
    exact ((show ∀ m b d, (input m b d).testBit 5= !b by decide +kernel) m v d).symm
  rw [request,if_neg (by omega),a,input,input,Nat.testBit_or,Nat.testBit_or]
  have q (u : Bool) : (if u then 0 else 32 : Nat).testBit i=false := by
    cases u
    · rw [if_neg (by decide),show 32=2^5 from rfl,Nat.testBit_two_pow,decide_eq_false (by omega)]
    simp
  rw [q,q]

theorem Ready.single (a : Ready x m b d) (j : Int) :
    request x (!b) j≠x j ↔ j= -1 := by
  by_cases e : j= -1
  · subst j
    simp [request,a.pin]
  simp [request,e]

theorem Ready.keep (a : Ready x m b d) : request x b=x := by
  funext j
  rw [request]
  split
  next e => rw [e,a.pin]
  rfl

private theorem layout (m : Mode) (b : Bool) (d : Digit) :
    let w := word m b d
    let v : Reg := ⟨w.testBit 5,w.testBit 4,w.testBit 3,w.testBit 2⟩
    v.a=b ∧ v.b=b ∧ v.value=d.val%4 ∧
    v.value+4*(w.testBit 0 ^^ (if m=fast then v.c && !v.d else v.c ^^ v.d)).toNat=d.val ∧
    w.testBit 6=true ∧ (∀ i : Fin 4, w.testBit (7+i.val)=false) := by
  decide +revert +kernel

theorem Running.layout (a : Running x m b d) :
    let v := view x 0
    v.a=b ∧ v.b=b ∧ v.value=d.val%4 ∧ read x m=d.val ∧ x 0=true ∧ Supply.Quiet x 0 2 := by
  have u := Octet.layout m b d
  have eq : view x 0=⟨(word m b d).testBit 5,(word m b d).testBit 4,
      (word m b d).testBit 3,(word m b d).testBit 2⟩ := by
    unfold view
    rw [show (0:Int)-1= -6+(5:Nat) from rfl,
      show (0:Int)-2= -6+(4:Nat) from rfl,show (0:Int)-3= -6+(3:Nat) from rfl,
      show (0:Int)-4= -6+(2:Nat) from rfl,a,a,a,a]
  dsimp only [read]
  rw [eq,show x (-6)=(word m b d).testBit 0 from a 0,show x 0=(word m b d).testBit 6 from a 6]
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,Supply.blank.mp ?_⟩
  intro j l h
  have b := u.2.2.2.2.2 ⟨(j-1).toNat,by omega⟩
  exact (show x j=x (-6+↑(7+(j-1).toNat:Nat)) by congr 1;omega).trans ((a _).trans b)

theorem Running.early (a : Running x m b d) :
    (view (frame x 2) 0).value=(move b d).val%4 ∧
    (view (frame x 2) 0).value=(view (frame x (period m)) 0).value := by
  obtain ⟨u,v,w,_,hi,e⟩ := a.layout
  have q := signed e (n:=1) (by decide) hi (u.trans v.symm)
  rw [u,w] at q
  have r : (view (frame x 2) 0).value=(move b d).val%4 := q.trans
    ((show ∀ b d, (d.val%4+1*delta b)%4=(move b d).val%4 by decide +kernel) b d)
  exact ⟨r,r.trans a.step.layout.2.2.1.symm⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
