import Rule30.CopperGuardApertureTrace
import Rule30.CopperGuardApertureCheck
import Rule30.CopperGuardReedHead
/-! No eastern continuation supplies fourteen literal low reads in
succession on the same Reed aperture. General Reed misses have
fifteen encodings and this bound does not apply to them. -/
namespace Rule30.Copper.GuardAperture
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (word_next)
open GuardReed (Rest Head fires reset transit)

def Cold (x : Row) (b : Int) := Rest x b ∧ word x b 8=8
def Streak (x : Row) (b : Int) (m : Nat) := ∀j<m,Cold (run x (11*j)) b
def view (x : Row) (b : Int) : Tape := fun t n => word (run x t) b n

variable {x : Row} {b : Int} {n t : Nat}

theorem Cold.low (h : Cold x b) : ¬fires x b := by
  have v := h.2
  rw [GuardReed.packed,h.1.2] at v
  unfold fires;omega

theorem Cold.literal (h : Cold x b) : Head x (b+7) ∧ x (b+7)=false := by
  have q := crop x b 7
  have z := word_bit x b (show 7<8 by decide)
  rw [h.2] at q z
  rw [Head,Int.add_sub_cancel]
  exact ⟨⟨h.1.1,q.symm⟩,z.symm⟩

theorem Cold.ofRead (h : Head x (b+7)) (e : x (b+7)=false) : Cold x b := by
  have f := GuardReed.rest h
  rw [Int.add_sub_cancel] at f
  rw [Head,Int.add_sub_cancel] at h
  refine ⟨f,?_⟩
  have y := crop x b 7
  have z := word_bit x b (show 7<8 by decide)
  rw [h.2] at y
  rw [show b+↑(7:Nat)=b+7 by omega,e] at z
  have v : ∀w : Fin 256,w.val%128=8 → w.val.testBit 7=false → w.val=8 := by decide +kernel
  exact v ⟨_,short x b 8⟩ y z

theorem guard (h : Streak x b 14) (u : t<144) : run x t (b-1)=light t := by
  have c := h (t/11) (by omega)
  have v := transit (a:=false) c.1 (by simp [c.low]) (t:=t%11) (by omega)
  have z := v.1 (b-1) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at z
  rw [z,bit,light]
  change pattern.testBit _ = pattern.testBit _
  congr 1
  omega

theorem moreBits :
    word x b (n+1)=word x b n ∨ word x b (n+1)=word x b n+2^n := by
  have r := crop x b n
  have z := short x b (n+1)
  rw [Nat.pow_succ] at z
  by_cases u : word x b (n+1)<2^n
  · rw [Nat.mod_eq_of_lt u] at r
    exact .inl r
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt u),Nat.mod_eq_of_lt (by omega)] at r
  omega

theorem trajectory (h : Streak x b 14) : Legal (view x b) := by
  refine ⟨fun _ => rfl,fun _ _ => moreBits,?_,?_⟩
  · intro t u n v r
    have m := (h (t/11) (by omega)).2
    rw [show 11*(t/11)=t by omega] at m
    rw [view,←m,Port.shrink _ _ _ _ (by omega)]
  intro t u n
  have z := word_next (run x t) (b-1) (n+1)
  rw [Int.sub_add_cancel,guard h (by omega)] at z
  rw [view,view,run,z,swept,Nat.testBit_or]
  rcases moreBits (x:=run x t) (b:=b) (n:=n+1) with r|r
  · rw [r,Bool.or_eq_true];exact .inl (keyBit _)
  rw [r,Bool.or_eq_true];exact .inr (keyBit _)

theorem limit : ¬Streak x b 14 := by
  intro h
  have v := ((trajectory h).accepted 38).possible
  rw [blocked] at v
  contradiction

theorem aperture : ¬∀j<14,Head (run x (11*j)) (b+7) ∧ run x (11*j) (b+7)=false :=
  fun h => limit (x:=x) (b:=b) (fun j u => Cold.ofRead (h j u).1 (h j u).2)

end Rule30.Copper.GuardAperture
