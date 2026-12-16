import Rule30.CopperGuardHarborReport

/-! An absorbing, readily checked state. The first 31 eastern
bits reproduce a translated clock. Either of two further bits can
enable this clock, independently of the remaining eastern row. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


def block : Nat := 0x635fb173
def Seal (x : Row) := word x 1 31=block ∧ (x 32 || x 33)=true

private theorem skew (t i : Nat) :
    Quick.Decade.field (t+8) (i+31)=Quick.Decade.field t i := by
  induction i generalizing t with
  | zero =>
    have s : ∀k : Fin 10,
        Quick.Decade.field (k.val+8) (0+31)=Quick.Decade.field k.val 0 := by
      decide +kernel
    have v := s ⟨t%10,by omega⟩
    simp only [Quick.Decade.field,Nat.mod_mod,show (t%10+8)%10=(t+8)%10 by omega] at v
    exact v
  | succ i ih =>
    rw [Nat.succ_add,Quick.Decade.backward,Quick.Decade.backward t i,ih,ground,
      show t+8+1=t+1+8 by omega,ih]
    rfl

theorem translated (h : Cap x 0 0) (m : word x 1 31=block) : Cap x 31 8 := by
  intro i l
  by_cases b : i≤0
  · rw [h _ b,show (31-i).toNat=(0-i).toNat+31 by omega]
    exact (congrArg Prod.fst (skew 0 _)).symm
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [←word_bit x 1 (show j<31 by omega),m,show (31-(1+↑j:Int)).toNat=30-j by omega]
  exact (show ∀k : Fin 31,block.testBit k.val=ground 8 (30-k.val) by decide +kernel) ⟨j,by omega⟩

theorem Seal.active (s : Seal x) (h : Cap x 0 0) (t : Nat) :
    Cap (run x t) 31 (8+t) := by
  have v := translated h s.1
  apply v.forever _ t t (by omega)
  intro j l r
  rw [show j=1 by omega]
  change localRule (x 31) (x 32) (x 33)=false
  rw [v.center,localRule,s.2]
  rfl

theorem Seal.tone (s : Seal x) (h : Cap x 0 0) (t : Nat) :
    run x t 1=decide (t%2=0) := by
  rw [s.active h t _ (by decide)]
  have m : ∀j : Fin 10,ground (8+j.val) 30=decide (j.val%2=0) := by decide +kernel
  rw [phase (q:=8+t%10) (by omega)]
  have e := m ⟨t%10,by omega⟩
  rw [show t%2=t%10%2 by omega]
  exact e

theorem Seal.quiet (s : Seal x) (h : Cap x 0 0) : Quiet x := by
  rintro t ⟨l,u,v⟩
  rw [s.tone h,decide_eq_false_iff_not] at u v
  omega

theorem Boot.closed (h : Boot x) {k : Nat}
    (m : Misses x k) (s : Seal (run x (10*k))) : Quiet x := by
  rw [h.quiet]
  intro j
  by_cases v : j<k
  · exact m _ v
  have b := h.every k
  have z := b.quiet.mp (s.quiet b.1) (j-k)
  rwa [gate,←run_add,show 10*k+10*(j-k)=10*j by omega] at z

end Rule30.Copper.GuardHarbor
