import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceWhen

/-!
One fixed thirteen-bit spacetime word for every illegal debit,
regardless of the output carry. The physical stencil follows a ray
east one cell per tick. Its end lies on the straight line moving
west 13 sites per 27 ticks. A legal program excludes the word on
the whole half-plane west of that line, boundary included.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def message (i : Fin 13) := (0x1556 : Nat).testBit i.val

def Note (x : Row) (t : Nat) (z : Int) :=
  ∀i : Fin 13,run x (t+i.val) (z-12+↑i.val)=message i

theorem Note.breaks {x : Row} {t : Nat} {z : Int} (f : Note x t z) : Bad x t z := by
  have h : run x (t+12) (z-12+12)=true := f 12
  have l : run x t (z-12+0)=false := f 0
  rw [show z-12+12=z by omega] at h
  rw [Int.add_zero] at l
  rw [Bad,h,l]
  decide

theorem sample (f : Mark x n (register c)) (d : Window x n (26+2) lead.testBit)
    (i : Fin 13) : steps x (7+i.val) (n+18)=message i := by
  have h : ∀b,∀j : Fin 13,(forecast (register b) lead (7+j.val)).testBit 18=message j :=
    by decide +kernel
  have l : 11≤(register c).length := by cases c <;> decide
  rw [read f.future d (by decide) (by omega),h]

theorem word (hn : 2≤n) (f : Mark x n (register c))
    (d : drop x n=prefixTape (command a b .down) s) (v : Stable s)
    (g : Window s 0 (26+2) lead.testBit) (z : sum c a b=true) (i : Fin 13) :
    steps x (535+i.val) (n+818)=message i := by
  obtain ⟨⟨m,r⟩,_⟩ := execute c a b .down hn f d v
  rw [(shape _ _ _).2,z,show 12*(29+delay .down true)=528 by rfl] at m r
  have h := sample m (by
    intro j l
    exact (congrFun r j).trans (by simpa using g j l)) i
  rw [←steps_add,←Nat.add_assoc,Nat.add_assoc n] at h
  exact h

variable (a b : Bits) (f : Meter.Program) (c : Bool)

theorem posted (j : Nat) (e : Meter.Safe a b f c j)
    (u : ¬Legal (Meter.value a b f c j) (f j) (out c a b j)) :
    Note (row (Meter.tape a b f c)) (540*j+535) (-287-260*↑j) := by
  simp [Legal,out] at u
  obtain ⟨v,r,s⟩ := u
  have p : Meter.value a b f c j=0 := by omega
  obtain ⟨l,g⟩ := Meter.position a b f c j e
  have z := g.trans (Meter.unpack a b f j)
  rw [v] at z
  rw [p] at l
  intro i
  have w := word (by omega) l.mark z (Meter.steady a b f _) (leadingSupply _ _ _ _) r i
  rw [show 12*0=0 by rfl,steps,←steps_add,←run_eq] at w
  simp only [atTime,Cascade.frame,Int.zero_add] at w
  rw [Nat.add_assoc,show -287-260*↑j-12+(↑i.val:Int)=
    ↑(540*j+(535+i.val):Nat)-↑(16+800*j+818:Nat) by omega]
  exact w

def detected (x : Row) := ∃t z,27*z+13*↑(t+12:Nat)=(-638:Int) ∧ Note x t z

theorem code :
    detected (row (Meter.tape a b f c)) ↔
    ∃j,Meter.Safe a b f c j ∧ ¬Legal (Meter.value a b f c j) (f j) (out c a b j) := by
  constructor
  · rintro ⟨t,z,h,q⟩
    exact (signal a b f c).mp ((onLine a b f c).mp ⟨t,z,h,q.breaks⟩)
  rintro ⟨j,e,u⟩
  exact ⟨540*j+535,-287-260*↑j,by omega,posted a b f c j e u⟩

theorem absent (h : ∀j,Meter.Safe a b f c j) (t : Nat) (z : Int) (l : z≤line (t+12)) :
    ¬Note (row (Meter.tape a b f c)) t z :=
  fun n => clear a b f c h t z l n.breaks

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
