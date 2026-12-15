import Rule30.TwoSixValveRotorEdit

/-!
The eight-cell detector includes the raw halt wire at offset
zero. Dropping that site still gives exact timing on legal
inputs. Seven consecutive sites are necessary for exact timing
for detectors confined to the control suffix.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (evolve)

def short : Detector := ⟨1,List.ofFn (fun j : Fin 7 => (96:Nat).testBit j.val),
  by intro h;have := congrArg List.length h;simp at this⟩

private theorem read7 {u : Row} {v : Nat} (h : ∀ i : Nat, u (1+i)=v.testBit i) :
    short.fires u ↔ v%2^7=96 := by
  have e : short.fires u ↔ ∀ i : Nat, i<7 → v.testBit i=(96:Nat).testBit i := by
    simp only [Detector.fires,short,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,h]
    exact ⟨fun g i l => g ⟨i,l⟩,fun g i => g i.val i.isLt⟩
  rw [e]
  constructor
  · intro f
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases l : i<7
    · simp [l,f i l]
    have g := Nat.testBit_lt_two_pow (show 96<2^i from
      Nat.lt_of_lt_of_le (show 96<2^7 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [l,g]
  intro f i l
  have q := congrArg (fun w : Nat => w.testBit i) f
  change (v%2^7).testBit i=(96:Nat).testBit i at q
  rw [Nat.testBit_mod_two_pow] at q
  simpa [l] using q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem pulse (x y : Bool) (t : Fin 64) :
    (evolve (code x y) t.val >>> 1)%2^7=96 ↔ x=true ∧ y=false ∧ t.val=7 := by
  rw [Nat.shiftRight_eq_div_pow]
  decide +revert

theorem Held.short {u : Row} {x y : Bool} (h : Held u x y) (t : Nat) :
    Rotor.short.fires (frame u t) ↔ x=true ∧ y=false ∧ t%64=7 := by
  have g (i : Nat) : frame u t (1+i)=(evolve (code x y) (t%64) >>> 1).testBit i := by
    rw [Nat.testBit_shiftRight,show (1:Int)+i=↑(1+i:Nat) by omega,h.phase]
  exact (read7 g).trans (pulse x y ⟨_,Nat.mod_lt _ (by decide)⟩)

def Exact (d : Detector) := ∀ x y : Bool, ∀ t : Nat,
  d.fires (frame (row x.toNat y.toNat) t) ↔ x=true ∧ y=false ∧ t%64=7

theorem short_exact : Exact short := by
  intro x y t
  have e (x : Bool) : positive x.toNat=x := by cases x <;> rfl
  rw [(ready ..).head.short,e,e]

variable {d : Detector}

private theorem collision (g : Exact d) {x y : Bool} {t : Nat} (e : t%64≠7)
    (f : ∀ i : Fin d.pattern.length,
      frame (row 1 0) 7 (d.start+i.val)=frame (row x.toNat y.toNat) t (d.start+i.val)) : False := by
  have a := (g true false 7).mpr ⟨rfl,rfl,rfl⟩
  exact e ((g x y t).mp (fun i => (f i).symm.trans (a i))).2.2

theorem anchored (g : Exact d) (s : d.start=0) : 8≤d.pattern.length := by
  by_cases l : 8≤d.pattern.length
  · exact l
  exfalso
  apply collision g (x:=false) (y:=true) (t:=9) (by decide)
  intro i
  rw [s,Int.zero_add,(ready ..).head.phase,(ready ..).head.phase]
  exact (show ∀ j : Fin 7, (1217:Nat).testBit j.val=(1345:Nat).testBit j.val
    by decide) ⟨i.val,by omega⟩

theorem minimum (g : Exact d) (s : 0≤d.start) : 7≤d.pattern.length := by
  by_cases l : 7≤d.pattern.length
  · exact l
  by_cases e : d.start=0
  · exact Nat.le_of_succ_le (anchored g e)
  exfalso
  by_cases k : d.start=1
  · apply collision g (x:=false) (y:=true) (t:=1) (by decide)
    intro i
    rw [show d.start+i.val=↑(1+i.val:Nat) by omega,(ready ..).head.phase,(ready ..).head.phase]
    exact (show ∀ j : Fin 6, (1217:Nat).testBit (1+j.val)=(1344:Nat).testBit (1+j.val)
      by decide) ⟨i.val,by omega⟩
  apply collision g (x:=true) (y:=false) (t:=39) (by decide)
  intro i
  let j := (d.start+i.val-2).toNat
  rw [show d.start+i.val=↑(2+j:Nat) by unfold j;omega,(ready ..).head.phase,(ready ..).head.phase]
  change (1217:Nat).testBit (2+j)=(1219:Nat).testBit (2+j)
  rw [←Nat.testBit_shiftRight,←Nat.testBit_shiftRight]
  rfl

end Rule30.Two.Six.Valve.Rotor
