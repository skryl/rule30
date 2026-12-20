import Rule30.LampStopBorrowToggleWatchRun

/-!
The operation and incoming register are both present in physical
cells at the beginning of each instruction. The next instruction's
register is their sum. A second cell carries the overflow, whose
stationary alarm already fired earlier in this same instruction.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile.Restart (rewind under)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {f : Program} {s : Bool} {x : Row}

private theorem tap : ∀op : Bool,
    rewind (initial false).clock 0 24 (Pair.raw (pulse op false 0)) 15=op := by
  decide +kernel

theorem operand (h : Fits x (board f s)) (n : Nat) : run x (96*n) (-39)=f n := by
  rw [show 96*n=24*(4*n) by omega,execute h (4*n) _ (by decide),face,if_pos (by decide),
    ready (tape f) (4*n) (-39) (by decide),prepare,tape,
    show 4*n/4=n by omega,show phase (4*n)=0 by apply Fin.ext;change 4*n%4=0;omega]
  change plant (initial false) (face (pulse (f n) false 0) (stock (tape f) (4*n+1))) (-39)=_
  rw [plant,if_pos (by decide),under,show (1-↑(24:Nat)-(-39)-1:Int).toNat=15 by decide,
    HiddenTile.Birch.sameRewind (v:=Pair.raw (pulse (f n) false 0)) _ _ _ _
      (fun k l => Pair.matchesRaw (face_sites _ _) k (by omega))]
  exact tap (f n)

theorem overflow (h : Fits x (board f s)) (n : Nat) :
    let c := value f s n && f n
    run x (96*n+48) (-8)=c ∧ run x (96*n+72) (-2)=c ∧ run x (96*n+96) (-8)=c := by
  have g := Toggle.read h (4*n+1+1) 15 (by decide)
  have r := Toggle.read h (4*n+2+1) 21 (by decide)
  have z := Toggle.read h (4*n+3+1) 15 (by decide)
  rw [show 24*(4*n+1+1)=96*n+48 by omega,
    show record f s (4*n+1+1)=_ from Watch.next_record f s n 1] at g
  rw [show 24*(4*n+2+1)=96*n+72 by omega,
    show record f s (4*n+2+1)=_ from Watch.next_record f s n 2] at r
  rw [show 24*(4*n+3+1)=96*n+96 by omega,
    show record f s (4*n+3+1)=_ from Watch.next_record f s n 3] at z
  have q : ∀u v : Bool,
      (pulse u v 1).bits.testBit 15=(v && u) ∧
      (pulse u v 2).bits.testBit 21=(v && u) ∧
      (pulse u v 3).bits.testBit 15=(v && u) := by decide +kernel
  obtain ⟨a,b,c⟩ := q (f n) (value f s n)
  exact ⟨g.trans a,r.trans b,z.trans c⟩

theorem half_adder (h : Fits x (board f s)) (n : Nat) :
    let y := run x (96*n)
    let z := run x (96*n+96)
    z (-19)=(y (-19) ^^ y (-39)) ∧
    z (-8)=(y (-19) && y (-39)) ∧
    (Watch.detector.fires (run x (96*n+24)) ↔ z (-8)=true) := by
  dsimp only
  rw [show 96*n+96=96*(n+1) by omega,register h (n+1),value,
    register h n,operand h n,show 96*(n+1)=96*n+96 by omega,
    (overflow h n).2.2,Watch.exact_time h,show (96*n+24)/96=n by omega,
    show (96*n+24)%96=24 by omega]
  simp

end Rule30.LampStop.Borrow.Toggle
