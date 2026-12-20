import Rule30.LampStopBorrowToggleReadMark

/-! Prove the full 28-cell coincidence. The current operand and
the decisive parts of the preceding operation occupy independent
parts of the same fixed window. -/
namespace Rule30.LampStop.Borrow.Toggle.Probe
open HiddenTile.Restart (rewind under)
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

def nearCode (op : Bool) := if op then 0x354 else 0x355

private theorem physical : ∀op, ∀i : Fin 13,
    rewind (initial false).clock 0 24 (Pair.raw (pulse op false 0)) (12-i.val)=
      (nearCode op).testBit i.val := by decide +kernel

private def bit (w : Word) (op : Bool) (i : Nat) :=
  if i<13 then (nearCode op).testBit i else w.bits.testBit (i-13)

private theorem selection : ∀u d op,
    (∀i : Fin 28, bit (pulse u d 3) op i.val=marker.testBit i.val) ↔
      u=true ∧ d=true ∧ op=true := by decide +kernel

variable {f : Program} {s : Bool} {x : Row}

private theorem localBit (h : Fits x (board f s)) (n : Nat) (i : Fin 28) :
    run x (96*n) (-36+↑i.val)=bit (record f s (4*n)) (f n) i.val := by
  rw [show 96*n=24*(4*n) by omega,execute h (4*n) _ (by omega),face,bit]
  by_cases l : i.val<13
  · rw [if_pos (by omega),if_pos l,
      ready (tape f) (4*n) _ (by omega),prepare,tape,show 4*n/4=n by omega,
      show phase (4*n)=0 by apply Fin.ext;change 4*n%4=0;omega]
    change plant (initial false) (face (pulse (f n) false 0) (stock (tape f) (4*n+1)))
      (-36+↑i.val)=_
    rw [plant,if_pos (by omega),under,
      show (1-↑(24:Nat)-(-36+↑i.val)-1:Int).toNat=12-i.val by omega,
      HiddenTile.Birch.sameRewind (v:=Pair.raw (pulse (f n) false 0)) _ _ _ _
        (fun k u => Pair.matchesRaw (face_sites _ _) k (by omega))]
    exact physical _ ⟨i.val,l⟩
  rw [if_neg (by omega),if_pos (by omega),if_neg l,
    show (-36+↑i.val+23:Int).toNat=i.val-13 by omega]

theorem contact (h : Fits x (board f s)) (n : Nat) :
    detector.fires (run x (96*n)) ↔
      ∃k,n=k+1 ∧ value f s k=true ∧ f k=true ∧ f (k+1)=true := by
  rw [fires]
  simp only [localBit h n]
  cases n with
  | zero =>
    rw [show record f s (4*0)=pulse false s 3 from rfl,selection]
    simp
  | succ k =>
    rw [show 4*(k+1)=4*k+3+1 by omega,
      show record f s (4*k+3+1)=_ from Watch.next_record f s k 3,selection]
    constructor
    · exact fun ⟨u,v,z⟩ => ⟨k,rfl,v,u,z⟩
    rintro ⟨j,e,v,u,z⟩
    cases e
    exact ⟨u,v,z⟩

theorem match_time (h : Fits x (board f s)) (t : Nat) :
    detector.fires (run x t) ↔
      ∃k,t=96*(k+1) ∧ value f s k=true ∧ f k=true ∧ f (k+1)=true := by
  constructor
  · intro z
    have q := on_time h t z
    rw [q,contact h] at z
    obtain ⟨k,l,w⟩ := z
    exact ⟨k,by omega,w⟩
  rintro ⟨k,rfl,w⟩
  exact (contact h _).mpr ⟨k,rfl,w⟩

end Rule30.LampStop.Borrow.Toggle.Probe
