import Rule30.QuickStopCadenceParityLoop

/-! The fixed board has one literal initial cell per input. The same reader covers every waiting, writing and terminal state. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

def closing (idx : Fin 28) (c : Cfg) (z : Nat) :=
  decide (z%2^20=0xa5a8e) && decide (z%2^35=(state false).get idx.val) &&
    decide (c.tape=(cycle c.phase).tape)

def checked (idx : Fin 28) : Nat → Cfg → Nat → Bool
  | 0,c,z => closing idx c z
  | n+1,c,z => Triplet.check z && visible (packed z (offset c.phase)) c &&
      if c.tape=[] then Triplet.call (advance z) else checked idx n (CTS.next c) (advance z)

variable {i : Fin 28} {n z : Nat} {c : Cfg}

theorem sound (e : checked i n c z=true) : Rel c (seedRow z) := by
  induction n generalizing c z with
  | zero =>
    simp only [checked,closing,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨a,b⟩,d⟩ := e
    have r : c=cycle c.phase := by
      cases c
      exact congrArg (CTS.Config.mk _) d
    rw [r]
    exact .loop _ ((Port.init a).neutral (east _ _) (i:=i) b)
  | succ n ih =>
    rw [checked,Bool.and_eq_true,Bool.and_eq_true] at e
    obtain ⟨⟨a,b⟩,d⟩ := e
    have f := Triplet.ready a
    have r := sampled (c:=c) f (east z 36) b
    split at d
    next h =>
      refine .done h f r ?_
      rwa [Triplet.replay a,Triplet.seen]
    next h =>
      refine .action h f r ?_
      rw [Triplet.replay a]
      exact ih d

def support : Nat := 0x3a24f98899a5a8e
def bits (a b : Bool) :=
  support ^^^ (if a then 2^28 else 0) ^^^ (if b then 2^26 else 0)
def board (a b : Bool) := seedRow (bits a b)

theorem layout (a b : Bool) (i : Int) :
    board a b i=(if i=29 then a else if i=27 then b else seedRow support i) := by
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),board,seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [board,seedRow,seedRow,Decade.east,Decade.east]
  by_cases hi : j<60
  · have m : ∀ a b : Bool,∀ j : Fin 60,
        (bits a b).testBit j.val=(if 1+(j.val:Int)=29 then a else
        if 1+(j.val:Int)=27 then b else support.testBit j.val) := by decide +kernel
    exact m a b ⟨j,hi⟩
  have bound : bits a b<2^60 := by cases a <;> cases b <;> decide
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
  rw [if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : support<2^60) h)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem load (a b : Bool) : Rel (start a b) (board a b) := by
  cases a <;> cases b
  · exact sound (z:=bits false false) (i:=0) (n:=3) (by decide +kernel)
  · exact sound (z:=bits false true) (i:=17) (n:=5) (by decide +kernel)
  · exact sound (z:=bits true false) (i:=13) (n:=6) (by decide +kernel)
  exact sound (z:=bits true true) (i:=0) (n:=13) (by decide +kernel)

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
