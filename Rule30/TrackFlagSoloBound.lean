import Rule30.TrackFlagSoloTiming

/-! An explicit injective packing of the whole reader. Bit bounds
exclude the fixed read-only appendant table and the external clock. -/
namespace Rule30.TrackPairRead.Solo
open TrackFlag.Slate
open TrackFlag.Slate.Registers (pair flag)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000

def frontCode : Single.Reader.State → Fin 39
  | .cold i => ⟨i.val,by omega⟩
  | .live i => ⟨3+i.val,by omega⟩
  | .pending b => ⟨37+b.toNat,by cases b <;> decide⟩

theorem frontUnique {a b : Single.Reader.State} (h : frontCode a=frontCode b) : a=b := by
  have y := congrArg Fin.val h
  cases a <;> cases b <;> simp only [frontCode] at y
  all_goals first | omega | congr 1
  all_goals first | exact Fin.ext (by omega) | skip
  rename_i u v
  cases u <;> cases v <;> first | rfl | contradiction

def count (p : CTS.Program) := 39*2*2*2*Registers.count p

def pack (s : State p) : Fin (count p) :=
  pair (pair (pair (pair (frontCode s.front) (flag s.first)) (flag s.second)) (flag s.third))
    (Registers.key s.buffer)

theorem distinguish {s t : State p} (h : pack s=pack t) : s=t := by
  rcases s with ⟨i,j,k,l,u⟩
  rcases t with ⟨a,b,c,d,v⟩
  simp only [pack] at h
  obtain ⟨r,y⟩ := Registers.split h
  obtain ⟨r1,y1⟩ := Registers.split r
  obtain ⟨r2,y2⟩ := Registers.split r1
  obtain ⟨r3,y3⟩ := Registers.split r2
  rw [frontUnique r3,Registers.bit y1,Registers.bit y2,Registers.bit y3,Registers.unique y]

theorem size {k : Nat} (h : Registers.count p≤2^k) : count p≤2^(k+9) := by
  rw [count,Nat.pow_add,Nat.mul_comm (2^k)]
  exact Nat.mul_le_mul (by decide) h

theorem bound : count Fixed.source≤2^92 ∧ count Twin.Fixed.program≤2^81 :=
  ⟨size Registers.eight,size Registers.twin⟩

end Rule30.TrackPairRead.Solo
