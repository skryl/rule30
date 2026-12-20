import Rule30.QuickStopFreeWave
import Rule30.QuickLibrarySteerCone

/-!
On the period-eleven Quick Stop installation, two sites just outside
the waiting region feed a gate. The intervening site is a second rail.
Its output alone determines whether to reset or to break, even when
the entire eastern continuation after the gate is arbitrary.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y u : Row} {a c : Bool}

def nand (a c : Bool) := !(a && c)

/-- The ordinary orbit can have both rails high when C is high.
Independent comparison inputs can always use complementary rails. -/
def rails (a b c : Bool) := (a || b) && (!a || !b || c)

structure Inputs (x u : Row) : Prop where
  west : ∀ i≤20, u i=run x 2 i
  data : rails (u 21) (u 22) (u 23)=true

structure Output (x y : Row) : Prop where
  west : ∀ i≤12, y i=run x 3 i
  frame : Has y (-8) 30 0x1917869e

theorem start (h : Primed x) : Has x (-11) 32 0xa5a8e9cd := by
  have l : Has x (-11) 11 0x1cd := by
    have table : ∀ i : Fin 11, (0x1cd:Nat).testBit i.val=(field 0 (11-i.val)).1 :=
      by decide +kernel
    intro i hi
    rw [table ⟨i,hi⟩,show (-11:Int)+↑i= -↑(11-i:Nat) by omega,h.1]
  have r : Has x (-11+↑(11:Nat)) 21 0x14b51d := by
    intro i hi
    rw [←h.2,←Agree.truncate _ _ _ hi,low_bit _ (by omega),move]
    congr 1
    omega
  exact l.append r

theorem header (h : Primed x) : Has (run x 2) (-9) 30 0x21e978e5 :=
  (Quick.Seven.Library.Steer.Cone.sound (t:=2) (m:=30) (start h) (by decide +kernel)).replace
    (by decide) (by decide)

private theorem load (h : Primed x) (b : Inputs x u) :
    Has u (-9) 32 (join 1 30 0x21e978e5 ((u 21).toNat+2*(u 22).toNat)) := by
  have p : Has u (-9) 30 0x21e978e5 := by
    intro i hi
    rw [b.west _ (by omega)]
    exact header h _ hi
  apply p.append (m:=2)
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · change ((u 21).toNat+2*(u 22).toNat).testBit 0=u 21
    cases u 21 <;> cases u 22 <;> decide
  change ((u 21).toNat+2*(u 22).toNat).testBit 1=u 22
  cases u 21 <;> cases u 22 <;> decide

theorem gate (h : Primed x) (b : Inputs x u) :
    Output x (step u) ∧ step u 22=nand (u 21) (u 23) := by
  have legal := b.data
  refine ⟨⟨?_,((load h b).after (m:=30) 1 (by decide)).replace (by decide) ?_⟩,?_⟩
  · intro i hi
    rw [run,step,step,b.west _ (by omega),b.west _ (by omega),b.west _ (by omega)]
  · revert legal
    cases u 21 <;> cases u 22 <;> cases u 23 <;> decide
  rw [step,show (22:Int)-1=21 by decide,show (22:Int)+1=23 by decide]
  revert legal
  cases u 21 <;> cases u 22 <;> cases u 23 <;> decide

def install (x : Row) (a c : Bool) : Row :=
  fun i => if i=21 then a else if i=22 then !a else if i=23 then c else run x 2 i

theorem separate (h : Primed x) (a c : Bool) :
    Output x (step (install x a c)) ∧ step (install x a c) 22=nand a c := by
  apply gate h (u:=install x a c)
  constructor
  · intro i hi
    rw [install,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  cases a <;> cases c <;> rfl

theorem armed (h : Primed x) (o : Output x y) : Armed (run y 8) := by
  have z := h.armed.reset h.wait
  have same (i : Int) (hi : i≤0) : run y 8 i=run x 11 i := by
    rw [show (11:Nat)=3+8 by decide,run_add]
    exact light_cone (fun k _ _ => o.west _ (by omega))
  have m : Has (run y 8) 0 7 29 :=
    (o.frame.after (m:=7) 8 (by decide)).replace (by decide) (by decide)
  refine ⟨fun i => (same _ (by omega)).trans (z.1 _),?_⟩
  change low (run y 8)%2^6=14%2^6
  apply Twenty.equal_mod
  intro i hi
  rw [low_bit _ (by omega),show (1:Int)+↑i=0+↑(i+1:Nat) by omega,←m _ (by omega)]
  exact (show ∀ i : Fin 6,(29:Nat).testBit (i.val+1)=(14:Nat).testBit i.val by decide)
    ⟨i,hi⟩

theorem reset (h : Primed x) (o : Output x y) (g : y 22=true) :
    Primed (run y 8) := by
  have edge : Has y (-8+↑(30:Nat)) 1 1 := by
    intro i hi
    rw [show i=0 by omega]
    exact g.symm
  have c : Has (run y 8) 0 21 0x14b51d :=
    (Quick.Seven.Library.Steer.Cone.sound (t:=8) (m:=21) (o.frame.append edge) (by decide +kernel)).replace
      (by decide) (by decide)
  refine ⟨(armed h o).1,?_⟩
  change low (move (run y 8))%2^21=0x14b51d%2^21
  apply Twenty.equal_mod
  intro i hi
  rw [low_bit _ (by omega),move,show (1:Int)+↑i-1=0+↑i by omega,←c _ hi]

theorem release (h : Primed x) (o : Output x y) (g : y 22=false) :
    First (trial (run y 8)) 1 := by
  have edge : Has y (-8+↑(30:Nat)) 1 0 := by
    intro i hi
    rw [show i=0 by omega]
    exact g.symm
  have c : Has (run y 8) 0 20 0xb51d :=
    (Quick.Seven.Library.Steer.Cone.sound (t:=8) (m:=20) (o.frame.append edge) (by decide +kernel)).replace
      (by decide) (by decide)
  have w : Has (run y 8) (-4) 4 3 := by
    have table : ∀ i : Fin 4, (3:Nat).testBit i.val=(field 0 (4-i.val)).1 :=
      by decide +kernel
    intro i hi
    rw [table ⟨i,hi⟩,show (-4:Int)+↑i= -↑(4-i:Nat) by omega,(armed h o).1]
  have v : Has (run (run y 8) 11) 7 5 18 :=
    (Quick.Seven.Library.Steer.Cone.sound (t:=11) (m:=5) (w.append c) (by decide +kernel)).replace
      (by decide) (by decide)
  have e : word (run (run y 8) 11)=18 := by
    change (low (move _) >>> 7)%2^5=18%2^5
    apply Twenty.equal_mod
    intro i hi
    rw [Nat.testBit_shiftRight,low_bit _ (by omega),move,show (1:Int)+↑(7+i:Nat)-1=7+↑i by omega,
      ←v _ hi]
  have f : word (run y 8)=10 := by
    change (low (move _) >>> 7)%2^5=10%2^5
    apply Twenty.equal_mod
    intro i hi
    rw [Nat.testBit_shiftRight,low_bit _ (by omega),move,show (1:Int)+↑(7+i:Nat)-1=0+↑(7+i:Nat)
       by omega,←c _ (by omega)]
    exact (show ∀ i : Fin 5,(0xb51d:Nat).testBit (7+i.val)=(10:Nat).testBit i.val by decide)
      ⟨i,hi⟩
  refine ⟨?_,?_⟩
  · change test (word (run (run y 8) 11))=true
    rw [e]
    decide
  intro i hi
  rw [show i=0 by omega]
  change test (word (run y 8))=false
  rw [f]
  decide

end Rule30.LampStop.Station
