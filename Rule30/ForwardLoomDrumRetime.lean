import Rule30.ForwardLoomDrumSplice

/-! The resulting distance and first alarm are those for the same
prefix and the entire unread suffix complemented. -/
namespace Rule30.ForwardLoom.Drum.Relay
open HiddenTile
open Source (Tape line)

variable {u v : Tape}

theorem last (u v : Tape) :
    Strip (movie u v (cut true (target u v))) (-43) 76 mark := by
  let w := target u v
  let m := loads true w
  let t := cut true w
  have l : 0<m := by unfold m loads;omega
  obtain ⟨a,b,_⟩ := (geometry true w).2.2
  change stage true w+1095*m=t+43 at b
  have e : stage true w≤t := by omega
  have z := ((falls u v).travel (m-1)).mark
  rw [←size_target,←Ruler.add,
    show 1095*(m-1)+1052=t-stage true w by omega] at z
  intro i hi
  rw [late e,show -43+↑i-↑t=gate w.length-1401*↑(m-1)-1401+↑i by
    change gate w.length+↑(stage true w)=306*↑m at a;omega]
  exact z i hi

theorem clean {t d gap : Nat} (p : Probe d gap)
    (h : t+gap<cut true (target u v)+43) {i : Int} (l : i≤↑d) :
    movie u v t i=clock t i := by
  obtain ⟨a,b,_⟩ := (geometry true (target u v)).2.2
  by_cases e : t≤stage true (target u v)
  · exact early e _ (by unfold Probe at p;omega)
  have s := falls u v
  rw [←size_target] at s
  have z := s.clean (m:=loads true (target u v))
    (t:=t-stage true (target u v)) (i:=i-↑t) p (by omega) (by omega)
  rw [stock_after _ true,show stage true (target u v)+(t-stage true (target u v))=t
    by omega] at z
  rw [late (by omega)]
  exact z

theorem loss {t d gap : Nat} (p : Probe d gap)
    (h : t+gap=cut true (target u v)+43) :
    movie u v t (↑d)≠clock t (↑d) := by
  obtain ⟨a,b,_⟩ := (geometry true (target u v)).2.2
  have l : 0<loads true (target u v) := by unfold loads;omega
  have e : stage true (target u v)≤t := by unfold Probe at p;omega
  have s := falls u v
  rw [←size_target] at s
  have z := s.loss (m:=loads true (target u v)) (t:=t-stage true (target u v))
    p (by omega)
  rw [stock_after _ true,show stage true (target u v)+(t-stage true (target u v))=t
      by omega,show gate (target u v).length-306*↑(loads true (target u v))-
      ↑(t-stage true (target u v))+↑d=↑d-↑t by omega] at z
  rw [late e]
  exact z

theorem exact_time (u v : Tape) :
    let c := cut true (target u v)
    note.fires (movie u v c) ∧ (∀ t, t<c → ¬note.fires (movie u v t)) ∧
    (∀ t, t<c+32 → movie u v t 0=clock t 0) ∧ movie u v (c+32) 0≠clock (c+32) 0 := by
  dsimp only
  refine ⟨marked (last u v),?_,?_,loss probe0 (by omega)⟩
  · intro t ht
    exact silent (t:=t) fun _ v => clean probe20 (by omega) v
  intro t ht
  exact clean probe0 (by omega) (by decide)

theorem delta (u v : Tape) :
    cut true (target u v)+1401*count true v=cut true (u++v)+1401*count false v := by
  rw [cut,cut,size_target,target,count_add,count_add,count_opposite,show (!true)=false by rfl]
  omega

theorem physical (u v : Tape) :
    let x := line true (u++v)
    let t := cut true (u++v)
    let r := cut true (target u v)
    (∀ j, j<t → ¬note.fires (run x j)) ∧ note.fires (run x t) ∧
    (∀ j, j<r → ¬note.fires (movie u v j)) ∧ note.fires (movie u v r) ∧
    (t=r ↔ count true v=count false v) ∧
    (t<r ↔ count true v<count false v) := by
  have a := (Source.installed (!true) true (u++v)).first
  have b := exact_time u v
  have := delta u v
  exact ⟨a.2,a.1,b.2.1,b.1,by omega,by omega⟩

end Rule30.ForwardLoom.Drum.Relay
