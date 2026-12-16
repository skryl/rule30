import Rule30.CyclicScanChimeReach

/-! The first nine-sample alarm starts exactly one tick before the first spatial Difference word. This includes the late branch and every tied orbit. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
variable {x : Row} {k t : Nat} {w : List Bool}

theorem early (e : Calibrated x k w) (h : w.count true<k)
    (a : t<Balance.arrival w) : seen x t ↔ t+1=Balance.arrival w := by
  let m := 17*(w.count true+1)
  have seq : Difference.pathTo k w=Balance.payload w++(Balance.blanks m++
      (Balance.blanks (17*k-m)++(Difference.bend++Balance.blanks 10))) := by
    unfold Difference.pathTo Difference.lead Balance.part Balance.blanks
    simp only [List.append_assoc]
    rw [←List.append_assoc (List.replicate m middle),Balance.concat,
      show m+(17*k-m)=17*k by unfold m;omega]
  rw [Calibrated,seq] at e
  have size := Balance.spanOf w
  have dur := Balance.duration_of w
  unfold Balance.crossing at dur
  rw [coordinate]
  by_cases f : t<68+ticks (Balance.payload w)
  · obtain ⟨j,p,r,c,b,y,_⟩ := Difference.cut e t f
    refine ⟨fun z => (exclude c _ ?_ ?_ z).elim,fun _ => by unfold Balance.arrival at *;omega⟩
    · rw [width_append,width_append,(Balance.plain _).1]
      unfold m Balance.launch Balance.port Balance.time at *;omega
    unfold Balance.launch Balance.port Balance.time at *;omega
  have g := e.travel
  have y := Balance.cold (Balance.strip g.1)
  have z := travel (m:=m) ⟨y,g.2⟩ (n:=0) (by decide)
    (t:=t-(68+ticks (Balance.payload w))) (by unfold m Balance.arrival at *;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega),
    show Balance.launch k w.length-↑(width (Balance.payload w))-10*↑m+2*↑(0:Nat)-
      ↑(t-(68+ticks (Balance.payload w)))= -12-↑t by
      unfold m Balance.launch Balance.port Balance.time at *;omega] at z
  rw [z]
  unfold m Balance.arrival at *;omega

theorem silent (e : Calibrated x k w) (l : Lower x k w.length) (h : w.count true=k)
    (t : Nat) : ¬seen x t := by
  by_cases b : t<stop k w.length
  · exact tiedBefore e h b
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  exact pinned e l h s

def first (x : Row) (t : Nat) := seen x t ∧ ∀u,u<t → ¬seen x u

theorem unique {s : Nat} (a : first x s) (b : first x t) : s=t :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => a.2 t h b.1)
    (Nat.le_of_not_gt fun h => b.2 s h a.1)

theorem east (e : Calibrated x k w) (h : w.count true<k) :
    first x (Balance.arrival w-1) := by
  have b : 1≤Balance.arrival w := by unfold Balance.arrival;omega
  refine ⟨(early e h (by omega)).mpr (by omega),?_⟩
  intro u l z
  have := (early e h (by omega : u<Balance.arrival w)).mp z
  omega

theorem west (e : Calibrated x k w) (l : Lower x k w.length) (h : k<w.count true) :
    first x (stop k w.length+15) := by
  refine ⟨(overshoot e l h (by omega)).mpr rfl,?_⟩
  intro u a z
  by_cases b : u<stop k w.length
  · exact lateBefore e h b z
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  have := (overshoot e l h (by omega : s≤15)).mp z
  omega

theorem reading (k : Nat) (w : List Bool) (t : Nat) :
    first ((Difference.code k).row w) t ↔
    Difference.firstAt ((Difference.code k).row w) (t+1) := by
  rw [Difference.reading,Difference.encoded]
  have e := Difference.upper k w
  have l := Difference.lower k w
  rcases Nat.lt_trichotomy (w.count true) k with h|h|h
  · have a := east e h
    have b : 1≤Balance.arrival w := by unfold Balance.arrival;omega
    constructor
    · intro y;have := unique y a;omega
    intro g
    rwa [show t=Balance.arrival w-1 by omega]
  · constructor
    · intro y;exact (silent e l h _ y.1).elim
    omega
  have a := west e l h
  constructor
  · intro y;have := unique y a;omega
  intro g
  rwa [show t=stop k w.length+15 by omega]

theorem correct (k : Nat) (w : List Bool) :
    (∃t,seen ((Difference.code k).row w) t) ↔ w.count true≠k := by
  rw [Difference.encoded]
  have e := Difference.upper k w
  have l := Difference.lower k w
  constructor
  · rintro ⟨t,b⟩ h;exact silent e l h t b
  intro h
  by_cases a : w.count true<k
  · exact ⟨_,(east e a).1⟩
  exact ⟨_,(west e l (by omega)).1⟩

end Rule30.CyclicScan.Chime
