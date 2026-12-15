import Rule30.HiddenTileBirchEdit

/-! A writer or generated-head veto on 11 retains the entire
first train. The memory has latched before the later reset. -/
namespace Rule30.HiddenTile.Birch
open Reed (history plain)
open Mast (writing reading site)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem writerHot :
    Mast.State true (history (plain true true) (writing true) (site true) 266) 0 := by
  have e :
      let v := Reed.drive 0 (Reed.seed true true) 2
      let k := Reed.drive (0+2) ((v-1) ^^^ 2^71) 264
      v≠0 ∧ k≠0 ∧ Mast.member true 0 ((k-1)%2^32)=true := by decide +kernel
  have h := Reed.driven (Mast.installed _) e.1
  have f := Reed.driven (h.change 71) e.2.1
  refine ⟨f.1,?_⟩
  rw [history,if_neg (by decide),Mast.altered,plain]
  change Mast.member true 0
    (Center.Reverse.word (run (Mast.flip (run (Mast.row (Reed.seed true true)) 2) ↑(71:Nat)) 264) 0 32)=true
  rw [(f.2 _).value]
  exact e.2.2

theorem childHot (u : Nat) :
    Mast.State true (history (plain true true) (reading true) 849 (266+u)) (u%14) := by
  have z : Mast.State true (history (plain true true) (reading true) 849 266) 0 := by
    rw [history,if_pos (by decide)]
    exact stored _
  have r (t : Nat) (i : Int) (l : i<↑(Mast.width true)) :
      history (plain true true) (reading true) 849 (266+(t+1)) i=
        step (history (plain true true) (reading true) 849 (266+t)) i := by
    change i<32 at l
    rw [←Nat.add_assoc]
    by_cases g : 266+t<reading true
    · rw [history,history,if_pos g]
      split
      · rfl
      rw [show reading true=266+t+1 by omega,Nat.sub_self,run,Mast.altered,
        Mast.flip,if_neg (by omega)]
      rfl
    rw [editResume _ _ _ _ _ (by omega)]
    rfl
  exact (z.robust (fun i => history (plain true true) (reading true) 849 (266+i))
    (fun _ _ => rfl) r u).1

def Keeps (d j : Nat) := ∀ u,
  Mast.State true (history (plain true true) d j (266+u)) (u%14)

theorem keepWrite : Keeps (writing true) (site true) := by
  intro u
  rw [editResume _ _ _ _ _ (by decide)]
  exact writerHot.after _

theorem retained {d j k : Nat} (h : Keeps d j) (l : k≤273) :
    detector.fires (history (Reed.start true true) d j (275+14*k)) := by
  have g := h (9+14*k)
  rw [show 266+(9+14*k)=275+14*k by omega,show (9+14*k)%14=9 by omega] at g
  exact (congruent (fun i lo _ => editCone _ _ _ _ _ _
    (fun m u _ => before true true m (by omega)))).mpr (hot g)

end Rule30.HiddenTile.Birch
