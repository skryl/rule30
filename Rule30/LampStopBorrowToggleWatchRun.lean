import Rule30.LampStopBorrowToggleWatchCheck
import Rule30.LampStopBorrowToggleRun

/-! The detector observes every carry on one ordinary orbit, with no
phase gating and no false hits before, between or after actual carries. -/
namespace Rule30.LampStop.Borrow.Toggle.Watch
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {f : Program} {s : Bool} {x : Row}

theorem next_record (f : Program) (s : Bool) (k : Nat) (i : Fin 4) :
    record f s (4*k+i.val+1)=pulse (f k) (value f s k) i := by
  rw [record,show (4*k+i.val)/4=k by omega,
      show phase (4*k+i.val)=i by apply Fin.ext;change (4*k+i.val)%4=i.val;omega]

theorem previous (f : Program) (s : Bool) (k : Nat) :
    ∃u d,record f s (4*k)=pulse u d 3 ∧ value f s k=(d ^^ u) := by
  cases k with
  | zero => exact ⟨false,s,rfl,by cases s <;> rfl⟩
  | succ k =>
    refine ⟨f k,value f s k,?_,rfl⟩
    rw [show 4*(k+1)=4*k+3+1 by omega]
    exact next_record f s k 3

theorem window (h : Fits x (board f s)) (n t : Nat) (l : t<24) :
    detector.fires (run x (24*n+t)) ↔
    shows (record f s n) (record f s (n+1)) t=true := by
  rw [run_add]
  apply measured (legal f s n) (Toggle.read h n) _ l
  rw [←run_add,←Nat.mul_succ]
  exact Toggle.read h _

theorem exact_time (h : Fits x (board f s)) (t : Nat) :
    detector.fires (run x t) ↔ t%96=24 ∧ value f s (t/96)=true ∧ f (t/96)=true := by
  let k := t/96
  let r : Fin 24 := ⟨t%24,by omega⟩
  have l : r.val=t%24 := rfl
  have u : k=t/96 := rfl
  by_cases e : t/24=4*k
  · obtain ⟨a,d,m,g⟩ := previous f s k
    have w := window h (4*k) r.val r.isLt
    rw [show 24*(4*k)+r.val=t by omega,m,
      show record f s (4*k+1)=pulse (f k) (value f s k) 0 from next_record f s k 0,
      g,seam a d (f k) r] at w
    simp [w,show t%96≠24 by omega]
  let i : Fin 3 := ⟨t/24-4*k-1,by omega⟩
  have p : i.val=t/24-4*k-1 := rfl
  have w := window h (4*k+i.castSucc.val+1) r.val r.isLt
  rw [show 24*(4*k+i.castSucc.val+1)+r.val=t by simp only [Fin.coe_castSucc];omega,
    next_record f s k i.castSucc,
    show 4*k+i.castSucc.val+1+1=4*k+i.succ.val+1 by simp;omega,
    next_record f s k i.succ,inside (f k) (value f s k) i r] at w
  rw [w,←u]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have q : t%96=24 ↔ i.val=0 ∧ r.val=0 := by omega
  rw [q]
  exact ⟨fun ⟨⟨z,m⟩,g⟩ => ⟨⟨m,g⟩,z⟩,fun ⟨⟨m,g⟩,z⟩ => ⟨⟨z,m⟩,g⟩⟩

theorem eventually (h : Fits x (board f s)) :
    detector.eventually x ↔ ∃n,value f s n=true ∧ f n=true := by
  constructor
  · rintro ⟨t,v⟩
    exact ⟨_,((exact_time h t).mp v).2⟩
  rintro ⟨n,v⟩
  exact ⟨96*n+24,(exact_time h _).mpr ⟨by omega,by rwa [show (96*n+24)/96=n by omega]⟩⟩

end Rule30.LampStop.Borrow.Toggle.Watch
