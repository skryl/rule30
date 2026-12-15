import Rule30.HiddenTileElmFirst

/-! Every qualifying run has the same first break and first word
time for its number of cards. The break time names the newer of
the two samples. -/
namespace Rule30.HiddenTile.Elm
open Rotor.Front.Pair.Compass (bit)
open Fir (view)
open Oak (Menu)

variable {r : Nat → Row} {t u n : Nat} {m : Menu} {s : Bool}

theorem Station.arrive (g : Station r t true) (l : u≤date t-18) :
    (look r t u 0≠bit (10*↑u) ↔ u=date t-18) ∧
    (u≤date t-40 → (detector.fires (look r t u) ↔ u=date t-40)) := by
  have a := (range t).2.2
  unfold date at *
  have q : 55≤travel (count t) := by unfold travel;omega
  by_cases h : u<t
  · have z := g.start u h ⟨0,by decide⟩
    dsimp only at z
    rw [Int.natCast_zero,Int.add_zero] at z
    rw [z]
    exact ⟨iff_of_false (by simp) (by omega), fun _ => iff_of_false (silent (g.start u h))
      (by omega)⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have z := Sent.first g.output a (t:=v) (by omega)
  rw [Fir.view_run,←g.after] at z
  have e : view (view (r (t+v)) (-8695)) (distance (count t))=look r t (t+v) := by
    funext i
    rw [look,view,view,view,site,Int.add_assoc]
  have f := congrFun e 0
  rw [view,Int.add_zero] at f
  rw [f,e,bit.same (i:=81+distance (count t)+10*↑v) (j:=10*↑(t+v:Nat))
    (by have := align t;unfold site at *;omega)] at z
  exact ⟨z.1.trans (by omega),fun h => (z.2 (by omega)).trans (by omega)⟩

def First (v : Nat → Row) (t : Nat) :=
  (∀u,u≤date t-40 → (detector.fires (v u) ↔ u=date t-40)) ∧
  (∀u,u+101≤date t-18 → (v (u+101) 0≠v u 0 ↔ u+101=date t-18))

theorem Station.first (g : Station r t true) : First (look r t) t := by
  refine ⟨fun _ h => (g.arrive (by omega)).2 h,?_⟩
  intro u h
  have e : look r t u 0=bit (10*↑u) := Classical.byContradiction
    (fun f => by have := (g.arrive (u:=u) (by omega)).1.mp f;omega)
  rw [e,bit.same (i:=10*↑u) (j:=10*↑(u+101:Nat)) (by omega)]
  exact (g.arrive h).1

theorem first (h : occupied (board m n s) n n) : First (run (board m n s)) (finish n) := by
  obtain ⟨g,e⟩ := initial m n s
  have q := g.output.station
  rw [(observed m s (Nat.le_refl n)).2] at h
  rw [e,h] at q
  rw [runBoard]
  exact q.first

end Rule30.HiddenTile.Elm
