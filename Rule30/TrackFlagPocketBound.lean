import Rule30.TrackFlagPocketPointer

/-! The first four packet positions each need one state. From
position four on, one prefix interval of the appropriate width
suffices. Packing this with the marker and appendant cursor gives
the claimed full finite control sizes. -/
namespace Rule30.TrackPairRead.Pocket
open TrackFlag.Slate.Registers (pair)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program}

def offset (i : Nat) := if i<4 then i else 3+2^(i-4)

theorem successor (i : Nat) : offset (i+1)=offset i+2^(i-4) := by
  by_cases y : i<4
  · rw [offset,offset,if_pos y,show i-4=0 by omega,show i+1-4=0 by omega,Nat.pow_zero]
    split <;> omega
  rw [offset,offset,if_neg y,if_neg (by omega),show i+1-4=i-4+1 by omega,Nat.pow_succ]
  omega

theorem increasing {i j : Nat} (h : i≤j) : offset i≤offset j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [successor]
    exact Nat.le_trans ih (Nat.le_add_right ..)

def piece (r : Partial) : Fin 4099 :=
  ⟨offset r.index.val+r.value.val,by
    have v := increasing (Nat.succ_le_of_lt r.index.isLt)
    rw [successor,show offset 16=4099 by rfl] at v
    omega⟩

theorem earlier {s t : Partial} (h : s.index.val<t.index.val) :
    (piece s).val<(piece t).val := by
  have v := increasing (Nat.succ_le_of_lt h)
  rw [successor] at v
  simp only [piece];omega

theorem indexed {s t : Partial} (h : piece s=piece t) : s=t := by
  have g : s.index=t.index := by
    apply Fin.ext
    rcases Nat.lt_trichotomy s.index.val t.index.val with a|a|a
    · have := earlier (s:=s) (t:=t) a;omega
    · exact a
    have := earlier (s:=t) (t:=s) a;omega
  rcases s with ⟨i,v⟩
  rcases t with ⟨j,w⟩
  change i=j at g
  subst j
  exact congrArg (Partial.mk i) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

def count (p : CTS.Program) := 46*4099*pointers p

def pack (r : Reader p) : Fin (count p) :=
  pair (pair (code r.delay) (piece r.packet.data)) (number r.packet.pointer)

theorem injective {s t : Reader p} (h : pack s=pack t) : s=t := by
  rcases s with ⟨a,⟨b,c⟩⟩
  rcases t with ⟨x,⟨y,z⟩⟩
  simp only [pack] at h
  obtain ⟨h₁,h₂⟩ := TrackFlag.Slate.Registers.split h
  obtain ⟨h₃,h₄⟩ := TrackFlag.Slate.Registers.split h₁
  rw [unique h₃,distinguish h₂,indexed h₄]

theorem size {n : Nat} (e : p.size=8) (h : (lengths p).sum≤n) :
    count p≤46*4099*(9+n) := by
  unfold count pointers
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) h)

theorem bound : count Fixed.source≤2^74 ∧ count Twin.Fixed.program≤2^63 :=
  ⟨Nat.le_trans (size Fixed.eight Fixed.size_bound) (by decide),
   Nat.le_trans (size (p:=Twin.Fixed.program) rfl Twin.Fixed.size_bound) (by decide)⟩

end Rule30.TrackPairRead.Pocket
