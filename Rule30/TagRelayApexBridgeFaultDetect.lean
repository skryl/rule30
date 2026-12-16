import Rule30.TagRelayApexBridgeFaultEdit
import Rule30.TagRelayApexLossDetect

/-! An unclocked dual-pattern receiver for the interrupted sensor stream. No fault data, command timing or table choices enter the detector. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Sixteen.Switch (Table)
namespace Bridge.Fault.Dual
open Repeater (Mask)
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble} {F : Nat → Table}

open Beacon.Long (program)

theorem protectedTrace (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask)
    (n : Nat) (l : t≤394912) :
    trial x a b (L*n+t) sensor=
      if label F b i n=5 ∧ a n=true then Loss.missed t else Fixed.tone (label F b i n) t := by
  have c := active g a b n
  have z := Repeater.bridgeGood _ c t l
  have u : t<L := by change t<541678;omega
  rw [atTick _ _ _ _ u,safe _ _ _ (by omega)]
  split
  · rename_i e
    obtain ⟨p,h⟩ := e
    rw [h,attempt,if_pos rfl]
    rw [p] at c
    change Ready _ (drive (script (F n)) _) 5 at c
    rw [drive,Cross.issue] at c
    have m : gap (script (F n))=43639 := by
      rw [gap,script,(Sixteen.Switch.geometry _).2]
    exact Loss.observe c (by omega) (by omega)
  rename_i h
  rw [←z]
  exact Classical.byContradiction (fun w => h ⟨((perturbation _ c (a n) (Nat.le_of_lt u)).mp w).1,
    ((perturbation _ c (a n) (Nat.le_of_lt u)).mp w).2.1⟩)

theorem classified (g : Ready x (Stream.tape (program F) 0) i)
    (a b : Mask) (dense hit : Bool) (n t : Nat) (l : t<L) :
    Loss.Detect.test Beacon.Long.count dense hit (trial x a b) (L*n+t) ↔
      label F b i n=5 ∧ a n=hit ∧ t=(if hit then 2104 else 2109) := by
  apply Loss.Detect.exactly (L:=L) (d:=394912) (by decide) (by decide) (by decide)
    (fun _ r => protectedTrace g a b n r) _ l
  intro j u v
  rw [←Nat.mul_succ,atTick _ _ _ _ (by change j<541678;omega),
    safe _ _ _ (by change j≤541678;omega),attempt,Loss.trial,
    if_pos (by omega : j<2066),ite_self]
  exact (Repeater.bridgeGood _ (active g a b (n+1))).blank j u v

theorem heard (g : Ready x (Stream.tape (program F) 0) i)
    (a b : Mask) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test Beacon.Long.count dense hit (trial x a b) t ↔
      ∃n,t=L*n+(if hit then 2104 else 2109) ∧ label F b i n=5 ∧ a n=hit := by
  constructor
  · intro h
    have r := Nat.div_add_mod t L
    have w := (classified g a b dense hit (t/L) (t%L)
      (Nat.mod_lt _ (by decide))).mp (by rwa [r])
    rw [w.2.2] at r
    exact ⟨_,r.symm,w.1,w.2.1⟩
  rintro ⟨n,rfl,d,e⟩
  exact (classified g a b dense hit n _ (by cases hit <;> decide)).mpr ⟨d,e,rfl⟩

theorem delivered (g : Ready x (Stream.tape (program F) 0) i)
    (a b : Mask) (dense : Bool) (t : Nat) :
    Loss.Detect.report Beacon.Long.count dense (trial x a b) t ↔
      ∃n,t=L*n+2104 ∧ label F b i n=5 :=
  Loss.Detect.report_iff (fun n => L*n) (fun n => label F b i n=5) a
    (heard g a b dense) t

end Bridge.Fault.Dual


end Rule30.TagRelay.Apex
