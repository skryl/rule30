import Rule30.DoubleRelayReelFourPin

/-!
Two consecutive four-site packets at 0..3 and 4..7. The last site of
the first is part of the operation on the second. In eleven ticks this
produces one of three four-site codes, retaining the first operand
and the conjunction in a compact form. The western source is uniform
over both operands. This module proves the common first stage.
-/
namespace Rule30.DoubleRelay.Reel.Nand
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

abbrev Pair := Bool × Bool
def code (a : Bool) := 3+8*a.toNat
def row (p : Pair) := code p.1+16*code p.2
def packet (x : Row) (p : Pair) := Has x 0 8 (row p)
def read (x : Row) : Pair := (x 3,x 7)
def update (p : Pair) : Pair := (!(p.1 && p.2),p.1)
def middle (p : Pair) := if p.1 then code (!p.2) else 6
def gate : Op := ⟨11,15,12383,9⟩
def load (y : Row) : Row := fun i => gate.load y (i-3)
def first (x : Row) : Row := fun i => run x 11 (i-1)

variable {x y : Row} {p : Pair}

theorem packet.read (d : packet x p) : Nand.read x=p := by
  have e (p : Pair) : ((row p).testBit 3,(row p).testBit 7)=p := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  exact (Prod.ext (d 3 (by decide)).symm (d 7 (by decide)).symm).trans (e p)

/-- Apart from the two contacts all six other sites are constant. -/
theorem fixed (i : Fin 8) (p : Pair) :
    (row p).testBit i.val=if i.val=3 then p.1 else if i.val=7 then p.2
    else (51:Nat).testBit i.val := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem packet.parts (d : packet x p) :
    Has x 0 4 (code p.1) ∧ Has x 4 4 (code p.2) := by
  have e (p : Pair) : row p=join 1 4 (code p.1) (code p.2) := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  rw [packet,e] at d
  exact Has.split d

def ring (a : Bool) := (Four.phase false a).value
def offset (x : Row) (k : Int) : Row := fun i => x (i+k)
theorem windowAt {k : Int} {v : Nat} (d : Has x k 4 v) :
    Four.window (offset x (k-12)) =
      (v.testBit 0,v.testBit 1,v.testBit 2,v.testBit 3) := by
  simp only [Four.window,offset]
  rw [d 0 (by decide),d 1 (by decide),d 2 (by decide),d 3 (by decide)]
  rw [show 12+(k-12)=k+↑(0:Nat) by omega,show 13+(k-12)=k+↑(1:Nat) by omega,
    show 14+(k-12)=k+↑(2:Nat) by omega,show 15+(k-12)=k+↑(3:Nat) by omega]

private theorem reading (a : Bool) {k : Int} (d : Has x k 4 (code a)) :
    Four.read (offset x (k-12))=ring a := by
  rw [Four.localRead,windowAt d]
  cases a <;> rfl

theorem packet.rings (d : packet x p) :
    Four.read (offset x (-12))=ring p.1 ∧ Four.read (offset x (-8))=ring p.2 :=
  ⟨reading _ d.parts.1,reading _ d.parts.2⟩

set_option maxHeartbeats 5000000 in
theorem safe : gate.Safe := by constructor <;> decide +kernel

theorem keep {k : Nat} (p : Pins x k y) : Pins (load x) (12+k) (load y) := by
  intro i lo hi
  apply preserve safe p (i-3) _ (by omega)
  change -(↑(15+k):Int)≤i-3
  omega

theorem command (l : LeftEq x (load y)) : Has x (-12) 12 95 := by
  intro i hi
  have b : (95:Nat).testBit i=(12383:Nat).testBit i := by
    have z (k : Fin 12) : (95:Nat).testBit k.val=(12383:Nat).testBit k.val :=
      by decide +revert +kernel
    exact z ⟨i,hi⟩
  rw [l _ (by omega),load,show -12+(i:Int)-3= -15+i by omega,b]
  exact (Routing.Op.ready safe y).1 i (show i<15 by omega)

theorem sent (l : LeftEq x (load y)) (d : packet x p) :
    LeftEq (first x) y := by
  let z : Row := fun i => x (i-(-3))
  have e : LeftEq z (gate.load y) := by
    intro i hi
    by_cases small : i < -3
    · rw [show z i=x (i-(-3)) by rfl,l _ (by omega),load,show i- (-3) -3=i by omega]
    · let j : Fin 3 := ⟨(i+3).toNat,by omega⟩
      have u : (row p).testBit j.val=(12383:Nat).testBit (12+j.val) := by
        have h (a b : Bool) (j : Fin 3) :
            (row (a,b)).testBit j.val=(12383:Nat).testBit (12+j.val) := by
          decide +revert +kernel
        exact h _ _ _
      have q : (12383:Nat).testBit (12+j.val)=gate.load y (-15+↑(12+j.val)) :=
        (Routing.Op.ready safe y).1 _ (show 12+j.val<15 by omega)
      have a := (d j.val (by omega)).symm.trans (u.trans q)
      dsimp only [z]
      have v : (j.val:Int)=i+3 := by dsimp [j];omega
      rwa [show 0+(j.val:Int)=i-(-3) by omega,show -15+(↑(12+j.val):Int)=i by omega] at a
  have f : gate.turn z=first x := by
    funext i
    change run (fun j => x (j-(-3))) 11 (i+11-15)=run x 11 (i-1)
    rw [Recurrent.translate]
    congr 1
    omega
  rw [← f]
  exact (readied safe e).2

set_option maxHeartbeats 5000000 in
private theorem check (p : Pair) : Check 20 (join 1 12 95 (row p)) 11 4 (middle p) 6 := by
  obtain ⟨a,b⟩ := p
  unfold Check
  decide +revert +kernel

theorem merged (l : LeftEq x (load y)) (d : packet x p) : Has (first x) 0 4 (middle p) := by
  have a := checked ((command l).append d) (check p) (by decide)
  intro i hi
  rw [a i hi,first]
  congr 1
  omega

/-- The first raw A selects a genuine Rule 110 update or the result
of the pulse on the second four-site code. The orbit itself is unedited. -/
theorem selection (l : LeftEq x (load y)) (d : packet x p) :
    Four.read (offset (first x) (-12)) =
      if x 3 then Four.update (Four.read (offset x (-8)))
      else (Four.phase false p.2).struck.value := by
  have aRead : x 3=p.1 := congrArg Prod.fst d.read
  rw [aRead,d.rings.2,Four.localRead,show (-12:Int)=0-12 by decide,windowAt (merged l d)]
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

end Rule30.DoubleRelay.Reel.Nand
