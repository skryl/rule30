import Rule30.HiddenTileElmCards

/-! Vetoing either occupied contact transfers a zero to all
later circuitry. A veto on the last job directly turns the
marker east. No edit can disturb the western oscillator early. -/
namespace Rule30.HiddenTile.Elm
open Fir (view)
open Ash (period)
open Oak (Menu Strike drive turn front gate tape edit updated)

variable {x : Row} {m : Menu} {n k d j i : Nat}

theorem Loaded.vetoLast (g : Loaded m n 0 x) (h : Oak.marked x n) (c : Strike d j) :
    Output (edit x n d j) (finish n) false := by
  have q := (g.live (i:=n) (by omega)).1
  have a := q.ready
  have b : (m n).use (gate x n 0)=true := (Cedar.transcript q.ready.window 0).2.2.2.2.2.mp h
  rw [b,arrive,gate] at a
  have z := canceled a c
  rw [Fir.view_history,←Alder.resume,←Alder.resume] at z
  rw [Output,edit,finish]
  have y : ∀ u : Row,view (view u (-8696)) 1=view u (-8695) := by
    intro u;funext v;rw [view,view,view];congr 1;omega
  rw [y] at z
  exact z

theorem Loaded.reset (g : Loaded m n 0 x) (l : k<n) (h : Oak.marked x k)
    (c : Strike d j) :
    Loaded m n (k+1) (edit x k d j (period*(k+1))) ∧
      edit x k d j (period*(k+1)) 0=false := by
  let u := front (gate x k)
  let v := drive.make (base m n (k+1))
  have p := (g.live (i:=k) (by omega)).1
  have a := Ash.ready (Oak.launch (p.earlier l)).1
  have e : (m k).use (gate x k 0)=true :=
    (Cedar.transcript (p.inputs (by omega)) 0).2.2.2.2.2.mp h
  rw [(Oak.launch (p.earlier l)).2,e] at a
  have z := a.edited (by have := c.early;omega : d≤4320) c.stored
  rw [Ash.editView] at z
  have w : Pine.Below (Ash.edited u d j 12958) (-8688) (Ash.mount v) := by
    intro i hi
    have r := z.2 (i+8689) (by omega)
    rw [view,view,show (-8689:Int)+(i+8689)=i by omega] at r
    exact r
  have r := Ash.guard w (s:=false) z.1
  dsimp only at r
  rw [Ash.edited,←Pine.afterEdit _ _ _ (by have := c.early;omega)] at r
  rw [←Oak.atHome _ _ _ _ _ c,Oak.crossing]
  obtain ⟨_,a,b,_⟩ := drive.send (y:=base m n (k+1)) r.1 r.2.2
  rw [Oak.action,r.2.1] at b
  exact ⟨a,b⟩

theorem Loaded.revised (g : Loaded m n 0 x) (h : Oak.marked x k)
    (c : Strike d j) (p : i≤n) :
    Loaded m n i (edit x k d j (period*i)) ∧
    edit x k d j (period*i) 0=updated m (x 0) k i := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,edit,Alder.change,if_pos (by omega)]
    exact ⟨g,rfl⟩
  | succ i ih =>
    rw [updated]
    split
    · subst i
      exact g.reset p h c
    rename_i e
    obtain ⟨q,s⟩ := ih (by omega)
    rw [Nat.mul_succ,Oak.localOrbit _ _ _ _ _ _ e c (by omega),←s]
    exact q.action p

theorem Loaded.changed (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k)
    (c : Strike d j) :
    Output (edit x k d j) (finish n) (updated m (x 0) k (n+1)) := by
  rw [updated]
  split
  · subst n
    exact g.vetoLast h c
  rename_i e
  obtain ⟨q,s⟩ := g.revised h c (Nat.le_refl n)
  rw [Output,finish,Oak.localOrbit _ _ _ _ _ _ e c (by decide),←s]
  exact q.deliver

theorem Loaded.veto (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k)
    (c : Strike d j) :
    Station (edit x k d j) (finish n) (updated m (x 0) k (n+1)) :=
  g.output.modified (g.changed l h c)
    (by have := c.early;unfold finish period;omega) (by omega)

end Rule30.HiddenTile.Elm
