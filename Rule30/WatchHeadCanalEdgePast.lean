import Rule30.WatchHeadCanalEdgeWord

/-! One fixed 96-tick history joins the blank right exterior
to the intact reference. Earlier rows are already blank at
all thirteen prospective observation sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def past := rewind source 15 96
def bits := 0x5dab10164d3b0cdc87d7ab95

theorem back : run past 96=source := (restored short 96).1

theorem empty : ∀ i>(-81:Int), past i=false := by
  intro i l
  exact (restored short 96).2 0 (by decide) i (by omega)

private theorem start : Fast.Top past (-175) bits := by
  apply recoverTop (t:=96) (show Finite past from ⟨_,empty⟩)
  intro i
  rw [frame,back,show -175+↑i+↑(96:Nat)=(-79:Int)+↑i by omega,
    show Ray.walk bits 96=2^80*23992+0x9fb41f95a6f04b107a5d by decide +kernel,
    Nat.testBit_two_pow_mul_add _ (by decide)]
  split
  · rename_i h
    rw [show (-79:Int)+↑i=0-↑(79-i:Nat) by omega,safe.1]
    have q : ∀ j : Fin 80, ground 8 (79-j.val)=
        (0x9fb41f95a6f04b107a5d:Nat).testBit j.val := by decide +kernel
    exact q ⟨i,h⟩
  rw [show (-79:Int)+↑i=1+↑(i-80:Nat) by omega,sourceTop]

private def clear (z s : Nat) :=
  !(decide (∀ i : Fin 6, z.testBit (s+i.val)=decide (3≤i.val)))

private def check : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,z => (decide (∀ h : Fin 13, clear z (175-distance h-t)=true)) &&
    check k (t+1) (Watched.Control.Motion.Vault.Ray.hop z)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem tested : check 96 0 bits=true := by decide +kernel

private theorem sound {t k z : Nat} (a : check k t z=true) (i : Nat) (hi : i<k)
    (h : Fin 13) : clear (Ray.walk z i) (175-distance h-(t+i))=true := by
  induction k generalizing t z i with
  | zero => omega
  | succ k ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at a
    cases i with
    | zero => exact a.1 h
    | succ i =>
      have e (u n : Nat) : Ray.walk u (n+1)=
          Ray.walk (Watched.Control.Motion.Vault.Ray.hop u) n := by
        induction n with
        | zero => rfl
        | succ n h => exact congrArg Watched.Control.Motion.Vault.Ray.hop h
      rw [e,show t+(i+1)=t+1+i by omega]
      exact ih a.2 i (by omega)

theorem history (h : Fin 13) (t : Nat) : ¬Seen (run past t) (-↑(distance h)) := by
  by_cases l : t<96
  · intro q
    have a := sound tested t l h
    rw [clear,Bool.not_eq_true',decide_eq_false_iff_not] at a
    apply a
    intro i
    have p := start.run t (175-distance h-(0+t)+i.val)
    have e := range h
    rw [frame,show (-175:Int)+↑(175-distance h-(0+t)+i.val:Nat)+↑t=
      -↑(distance h)+↑i.val by omega] at p
    exact p.symm.trans (q i)
  rw [show t=96+(t-96) by omega,run_add,back]
  exact (word h _).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
