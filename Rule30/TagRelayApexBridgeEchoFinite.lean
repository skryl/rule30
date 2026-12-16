import Rule30.TagRelayApexBridgeEcho
import Rule30.TagRelayApexBeaconLongStock
import Rule30.TagRelayApexSelvedgeFlipEcho

/-! The two-column comparison on fixed exterior backgrounds. A finite sequence includes the last visit, followed by agreement forever. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Bridge
open Sixteen.Switch (Table)
open Beacon.Long (commands value evaluation)
open Selvedge
variable {x v : Row} {i a : Nibble} {r : Nat} {fs : List Table}

def different (fs : List Table) (i a : Nibble) (t : Nat) :=
  ∃n,n≤fs.length ∧ t=541678*n+2115 ∧ (value (fs.take n) i=5 ↔ value (fs.take n) a≠5)

theorem counted (fs : List Table) (i a : Nibble) (t : Nat) :
    Selvedge.Flip.differences (commands fs) i a t ↔ different fs i a t := by
  constructor
  · rintro ⟨u,v,e,w,b⟩
    obtain ⟨f,g,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    change t=Sequence.size (commands f)+2115 at w
    change Sequence.eval (commands f) i=5 ↔ Sequence.eval (commands f) a≠5 at b
    rw [(evaluation f i).1] at w
    rw [(evaluation f i).2,(evaluation f a).2] at b
    exact ⟨f.length,by simp,w,by rw [List.take_left];exact b⟩
  rintro ⟨n,l,rfl,d⟩
  refine ⟨commands (fs.take n),commands (fs.drop n),?_,?_,?_⟩
  · rw [commands,commands,commands,←List.map_append,List.take_append_drop]
  · rw [(evaluation _ i).1,List.length_take_of_le l]
  rw [Selvedge.Flip.marks,(evaluation _ i).2,(evaluation _ a).2]
  exact d

theorem finite (g : Wide.Installed x r (commands fs) i)
    (h : Wide.Installed v r (commands fs) a) (t : Nat) :
    run x t sensor≠run v t sensor ↔ different fs i a t := by
  rw [←counted]
  apply Selvedge.Flip.finite (c:=Wide.adjust r (commands fs)) g h
  intro c hc
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hc
  exact audibleCompile f

theorem boardTrace (r : Nat) (fs : List Table) (i a : Nibble) (t : Nat) :
    run (Wide.board r (commands fs) i) t sensor≠run (Wide.board r (commands fs) a) t sensor
      ↔ different fs i a t :=
  finite (fs:=fs) (Wide.initial _ _ _) (Wide.initial _ _ _) _

theorem replayTrace (r : Nat) (fs : List Table) (i a : Nibble) (t : Nat)
    (l : t≤Wide.endTime r (commands fs)+2420) :
    run (Wide.segment r (commands fs) i Wide.lower) t sensor≠
      run (Wide.segment r (commands fs) a Wide.lower) t sensor ↔ different fs i a t := by
  rw [Wide.column _ _ _ _ l,Wide.column _ _ _ _ l,boardTrace]

theorem settled (g : Wide.Installed x r (commands fs) i)
    (h : Wide.Installed v r (commands fs) a) (t : Nat) (l : 541678*fs.length+2115<t) :
    run x t sensor=run v t sensor := by
  apply Classical.byContradiction
  intro u
  obtain ⟨n,p,e,_⟩ := (finite g h t).mp u
  omega

end Bridge


end Rule30.TagRelay.Apex
