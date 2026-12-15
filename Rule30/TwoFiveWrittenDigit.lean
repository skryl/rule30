import Rule30.TwoFiveVelocityBorrow

/-! A fresh observation at the terminal digit of a physical debit.
The sensor consumes the seven cells emitted by the last digit stage.
Its guarded output is the high bit of that written digit. -/
namespace Rule30.Two.Feedback.Five.Written
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Cascade (Digit Stage Train closing minus digit word)
open Routing Routing.Op Packet Plan.Packed
open Ruler (frame)

def raw (d : Digit) (q : Bool) : Nat :=
  [34,127,114,50,42,118,126,58][2*d.val+q.toNat]!
def Known (x : Row) (j : Int) := ∃ d q, Has x j 7 (raw d q)
def sensor : Op := ⟨9,11,1671,8⟩

variable {x y : Row} {j : Int} {d : Digit} {ds : List Digit}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem safe : sensor.Safe := by constructor <;> decide +kernel

private theorem tested (d : Digit) (q : Bool) (v : Fin 32) :
    agree 7 (evolve (join 1 18 (join 1 16 (word d) (q.toNat+2)) v.val) 8)
      (raw d q)=true := by
  decide +revert +kernel

theorem raw_stage (h : Stage x j d) : Has (frame x 8) j 7 (raw d (x (j+16))) := by
  let q := x (j+16)
  have f : Has x j 16 (word d) := fun i hi => (h.1 i hi).symm
  have g : Has x (j+16) 2 (q.toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [show j+16+↑(0:Nat)=j+16 by omega]
      change (q.toNat+2).testBit 0=q
      cases q <;> decide
    rw [show j+16+↑(1:Nat)=j+17 by omega,h.2]
    cases q <;> decide
  let r := Center.Reverse.word x (j+18) 5
  have hr : r<32 := Center.Reverse.short ..
  have v : Has x (j+18) 5 r := fun _ hi => Center.word_bit _ _ hi
  have z := ((f.append g).append v).after (m:=7) 8 (by decide)
  have a := z.replace (Nat.le_refl _) (tested d q ⟨r,hr⟩)
  intro i hi
  rw [frame,show j+i+↑(8:Nat)=j+↑(8:Nat)+i by omega]
  exact a i hi

theorem stage (h : Stage x j d) : Known (frame x 8) j := ⟨d,_,raw_stage h⟩

theorem digit_lt (x : Row) (j : Int) : digit x j<4 := by
  rw [digit]
  cases x (j+6) <;> cases x (j+3) <;> decide

private theorem digit_bit (x : Row) (j : Int) : x (j+3)=true ↔ 2≤digit x j := by
  rw [digit]
  cases x (j+6) <;> cases x (j+3) <;> decide

theorem terminal (h : Train x j ds) (pos : 0<ds.length) :
    let k := ds.length
    let z := frame x (8*k)
    let i := j-16*k
    Known z i ∧ closing x j k<4^k ∧
      (z (i+3)=true ↔ 2*4^(k-1)≤closing x j k) := by
  induction ds generalizing x j with
  | nil => simp at pos
  | cons d ds ih =>
    obtain ⟨a,b⟩ := h
    have small := digit_lt (frame x 8) (j-16)
    by_cases e : ds.length=0
    · dsimp only
      rw [List.length_cons,e,closing,closing,show 8*(0+1)=8 by decide,
        show j-16*↑(0+1:Nat)=j-16 by omega,digit_bit]
      exact ⟨stage a,by simpa using small,by simp⟩
    obtain ⟨f,g,r⟩ := ih b (by omega)
    dsimp only
    rw [List.length_cons,closing,Nat.pow_succ,show 8*(ds.length+1)=8+8*ds.length by omega,
      Ruler.add,show j-16*↑(ds.length+1:Nat)=j-16-16*ds.length by omega,r,
      Nat.add_sub_cancel]
    have pw : 4^ds.length=4^(ds.length-1)*4 := by
      rw [← Nat.pow_succ,show (ds.length-1).succ=ds.length by omega]
    exact ⟨f,by omega,by omega⟩

private theorem sensorTable (d : Digit) (q : Bool) (z : Fin 4) :
    agree 2 (evolve (join 1 18 (join 1 11 sensor.bits (raw d q)) z.val) 9)
      (2+((raw d q).testBit 3).toNat)=true := by
  decide +revert +kernel

theorem sense (h : Known x 0) (a : sensor.Present x) :
    Guarded.after x 9 11 0=x 3 ∧ Guarded.after x 9 11 1=true := by
  obtain ⟨d,q,b⟩ := h
  let r := Center.Reverse.word x 7 2
  have hr : r<4 := Center.Reverse.short ..
  have v : Has x 7 2 r := fun _ hi => Center.word_bit _ _ hi
  have z := ((Has.append a b).append v).after (m:=2) 9 (by decide)
  have f := z.replace (Nat.le_refl _) (sensorTable d q ⟨r,hr⟩)
  have bits (v : Bool) : (2+v.toNat).testBit 0=v ∧ (2+v.toNat).testBit 1=true :=
    by decide +revert +kernel
  obtain ⟨u,k⟩ := bits ((raw d q).testBit 3)
  exact ⟨(f 0 (by decide)).symm.trans (u.trans (b 3 (by decide))),
    (f 1 (by decide)).symm.trans k⟩

end Rule30.Two.Feedback.Five.Written
