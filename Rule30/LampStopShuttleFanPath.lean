import Rule30.LampStopShuttleFan

/-!
One new high can control four later highs. The four output positions
are independent of the ticket on the initial row, both absolutely and
in right-moving coordinates. At the first generated observation the
same four moving positions still have fixed values.
-/
namespace Rule30.LampStop.Shuttle.Fan
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 4200

def quartet (f : Fin 206 → Bool) := [f 98,f 99,f 100,f 120]
def row (y : Row) (z : Int) : Fin 206 → Bool := fun i => y (z+↑i.val)
def marks (y : Row) (z : Int) := quartet (row y z)
def four (b : Bool) := [b,b,b,b]

variable {x : Row} {z : Int} {m k e j : Nat} {b : Bool}

private theorem shape : ∀ b : Bool,
    let a := trit.command (command b)
    let f := fun i : Fin 206 => a.testBit i.val
    f 174=false ∧ f 175=false ∧ f 176=b ∧
    quartet f=[true,false,false,false] ∧
    quartet (fun i => a.testBit (54+i.val))=[true,false,false,false] ∧
    quartet (fun i => (evolve a 1).testBit i.val)=[true,false,true,true] ∧
    quartet (fun i => (evolve a 54).testBit i.val)=four b := by decide +kernel

theorem history (h : Has x z 326 (trit.command (command b))) :
    x (z+174)=false ∧ x (z+175)=false ∧ x (z+176)=b ∧
    step x (z+175)=b ∧
    marks x z=[true,false,false,false] ∧
    marks x (z+54)=[true,false,false,false] ∧
    marks (step x) (z+1)=[true,false,true,true] ∧
    marks (run x 54) (z+54)=four b := by
  have u := shape b
  dsimp only at u
  have r : step x (z+175)=b := by
    rw [step,show z+175-1=z+174 by omega,show z+175+1=z+176 by omega,
      ←show (trit.command (command b)).testBit 174=x (z+174) from h 174 (by decide),
      ←show (trit.command (command b)).testBit 175=x (z+175) from h 175 (by decide),
      ←show (trit.command (command b)).testBit 176=x (z+176) from h 176 (by decide)]
    cases b <;> decide +kernel
  refine ⟨(h 174 (by decide)).symm.trans u.1,(h 175 (by decide)).symm.trans u.2.1,
    (h 176 (by decide)).symm.trans u.2.2.1,r,?_,?_,?_,?_⟩
  · rw [marks,←u.2.2.2.1]
    exact congrArg quartet (funext fun i => (h i.val (by omega)).symm)
  · rw [marks,←u.2.2.2.2.1]
    apply congrArg quartet
    funext i
    rw [row,h _ (by omega)]
    congr 1
    omega
  · rw [marks,←u.2.2.2.2.2.1]
    exact congrArg quartet (funext fun i => (h.after (m:=206) 1 (by decide) i.val i.isLt).symm)
  rw [marks,←u.2.2.2.2.2.2]
  exact congrArg quartet (funext fun i => (h.after (m:=206) 54 (by decide) i.val i.isLt).symm)

def flip (y : Row) (a : Int) : Row := fun i => if i=a then !y i else y i
def toggled (j e : Nat) (b : Bool) :=
  evolve (frame j b ^^^ (2^bit j)) (age e-age j)

private theorem move {n a : Nat} (h : Has x z n a) (k : Nat) :
    Has (flip x (z+↑k)) z n (a ^^^ (2^k)) := by
  intro i hi
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h i hi,flip]
  by_cases g : i=k
  · subst i;simp
  simp [Ne.symm g,show z+↑i≠z+↑k by omega]

private theorem chart : ∀ j : Fin 2,∀ e : Fin 3,∀ b : Bool,j.val≤e.val →
    let f := fun i : Fin 206 => (toggled j.val e.val b).testBit i.val
    trace f e.val=message e.val (!b) ∧
    (e.val=2 → quartet f=four (!b)) := by decide +kernel

theorem causal (h : Has x (anchor m k) 326 (trit.command (command b)))
    (a : j≤1) (d : j≤e) (l : e≤2) :
    let y := flip (run x (age j)) (pin m k j)
    let z := run y (age e-age j)
    slice z m k e=message e (!b) ∧ (e=2 → marks z (port m k e)=four (!b)) := by
  have lo : age j≤age e := by
    unfold age
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have g : Has (run x (age j)) (port m k j) (326-2*age j) (frame j b) :=
    h.after _ (by have := ageBound j;omega)
  have p : Has (run (flip (run x (age j)) (pin m k j)) (age e-age j))
      (port m k e) 206 (toggled j e b) := by
    rw [show port m k e=port m k j+↑(age e-age j:Nat) by unfold port;omega]
    exact (move g (bit j)).after _ (by have := ageBound e;omega)
  have u := chart ⟨j,by omega⟩ ⟨e,by omega⟩ b d
  dsimp only at *
  constructor
  · rw [slice,←u.1]
    exact congrArg (fun g => trace g e) (funext fun i => (p i.val i.isLt).symm)
  intro v
  rw [marks,←u.2 v]
  exact congrArg quartet (funext fun i => (p i.val i.isLt).symm)

end Rule30.LampStop.Shuttle.Fan
