import Rule30.DrumEastLampThreeLive

/-! Physical coordinates for the controlled register. The observations
through tick 11 include every ternary truth table. Those readings are
passive. Only the two specified ports have a write theorem here. -/
namespace Rule30.DrumEast.Lamp.Three
open DrumMirror.Rail (shift shifted)
open Recurrent (frame translate)
open Roll (atSame)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def time (j : Nat) := 2925+1170*j
def site (j : Nat) := -1362-540*(j:Int)
def block (j : Nat) := 76+30*j

def earlyEdit (x : Row) (j : Nat) (w : Bool) :=
  put (run x (time j+1)) (site j+516) w

def lateEdit (x : Row) (j : Nat) (v w : Bool) :=
  put (run (earlyEdit x j w) 51) (site j+493) v

variable (a b c : Bool) (tail : Row) (j : Nat)

theorem alignment (t : Nat) (i : Int) :
    run (epoch (base a b c tail) j) t i=
      run (row a b c tail) (time j+t) (site j+i) := by
  unfold epoch frame
  rw [translate,← run_add,row,shifted]
  unfold time site
  exact atSame (by omega) (by omega)

theorem visible :
    let x := row a b c tail
    run x (time j) (site j+17)=a ∧ run x (time j) (site j+655)=bit a b j ∧
    run x (time j) (site j+521)=bit (!a) c j ∧ Penta.Tern.lamp x (block j)=a := by
  have h := active a b c tail j
  have e := h.lamp
  unfold frame at e
  rw [translate,← run_add,alignment] at e
  have u := alignment a b c tail j 0
  dsimp only [run,Nat.add_zero] at u
  dsimp only
  rw [← u,← u,← u]
  refine ⟨h.read.1,h.read.2.1,h.read.2.2,Eq.trans ?_ e⟩
  unfold Penta.Tern.lamp block time site
  exact atSame (by omega) (by omega)

theorem generated :
    let x := row a b c tail
    let y := bit a b j
    let z := bit (!a) c j
    run x (time j+1) (site j+516)=earlyBit a y z ∧
    run x (time j+52) (site j+493)=lateBit a y ∧
    run x (time (j+1)) (site (j+1)+655)=xor y a ∧
    run x (time (j+1)) (site (j+1)+521)=xor z (!a) := by
  have h := active a b c tail j
  obtain ⟨l,u⟩ := h.ports (run (epoch (base a b c tail) j) 1 516)
  rw [sameSecond,frame,alignment] at u
  rw [alignment] at l
  have e := visible a b c tail (j+1)
  exact ⟨l,u,e.2.1,e.2.2.1⟩

theorem truthTable (g : Gate) :
    run (row a b c tail) (time j+delay g) (site j+↑(delay g+offset g))=
      value g a (bit a b j) (bit (!a) c j) := by
  rw [← alignment]
  exact tap ((active a b c tail j) 0).data g

private def table (a b c d e f g h : Bool) : Gate :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+
    64*g.toNat+128*h.toNat)%256,by omega⟩

private theorem encode : ∀a b c d e f g h,
    let t := table a b c d e f g h
    value t false false false=a ∧ value t true false false=b ∧
    value t false true false=c ∧ value t true true false=d ∧
    value t false false true=e ∧ value t true false true=f ∧
    value t false true true=g ∧ value t true true true=h := by decide +kernel

/-- A fixed time and site relative to every slot boundary realize the
same function for every choice of input, tail and slot number. -/
theorem allFunctions (f : Bool → Bool → Bool → Bool) :
    ∃ t k : Nat,t≤11 ∧ k+t<660 ∧ ∀a b c tail j,
      run (row a b c tail) (time j+t) (site j+k)=f a (bit a b j) (bit (!a) c j) := by
  let g := table (f false false false) (f true false false)
    (f false true false) (f true true false) (f false false true) (f true false true)
    (f false true true) (f true true true)
  have e (x y z : Bool) : value g x y z=f x y z := by
    obtain ⟨p,q,r,s,t,u,v,w⟩ := encode (f false false false) (f true false false)
      (f false true false) (f true true false) (f false false true) (f true false true)
      (f false true true) (f true true true)
    cases x <;> cases y <;> cases z <;> assumption
  obtain ⟨l,k,_⟩ := taps g
  refine ⟨delay g,delay g+offset g,l,by omega,?_⟩
  intro u v w tail j
  exact (truthTable u v w tail j g).trans (e ..)

theorem intervened (w : Bool) :
    second (epoch (base a b c tail) j) w=
      shift (run (earlyEdit (row a b c tail) j w) 51) (24-site j) := by
  have e : put (run (epoch (base a b c tail) j) 1) 516 w=
      shift (earlyEdit (row a b c tail) j w) (-site j) := by
    funext i
    rw [put,alignment,shift,earlyEdit,put]
    split <;> split <;> first | rfl | omega | exact atSame rfl (by omega)
  funext i
  unfold second frame firstWrite
  rw [translate,← run_add,e,shifted,shift]
  exact atSame (by omega) (by omega)

theorem intervention (v w : Bool) :
    update (epoch (base a b c tail) j) v w=
      shift (run (lateEdit (row a b c tail) j v w) 1118) (-site (j+1)) := by
  have e : put (second (epoch (base a b c tail) j) w) 517 v=
      shift (lateEdit (row a b c tail) j v w) (24-site j) := by
    funext i
    rw [put,intervened,shift,shift,lateEdit,put]
    split <;> split <;> first | rfl | omega
  funext i
  rw [update,e,frame,shifted,shift]
  unfold site
  exact atSame (by omega) (by omega)

theorem diagnostic (v w : Bool) :
    let x := row a b c tail
    let y := run (lateEdit x j v w) 1118
    run (earlyEdit x j w) 51 (site j+493)=lateBit a (bit a b j) ∧
    y (site (j+1)+17)=a ∧
    y (site (j+1)+655)=dataB a (bit a b j) v ∧
    y (site (j+1)+521)=dataC a (bit (!a) c j) w := by
  have h := active a b c tail j
  have p := (h.ports w).2
  rw [intervened,shift,show 517-(24-site j)=site j+493 by omega] at p
  have e := (h.write v w).read
  rw [intervention,shift,shift,shift,
      show 17- -site (j+1)=site (j+1)+17 by omega,
      show 655- -site (j+1)=site (j+1)+655 by omega,
      show 521- -site (j+1)=site (j+1)+521 by omega] at e
  exact ⟨p,e⟩

end Rule30.DrumEast.Lamp.Three
