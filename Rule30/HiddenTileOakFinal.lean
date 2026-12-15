import Rule30.HiddenTileOakArray

/-! The final marker and the preceding signals are valid also
when any occupied contact was changed on an earlier turn. -/
namespace Rule30.HiddenTile.Oak
open Ash (period)
open Fir (view)

def Reports (m : Menu) (n : Nat) (r : Nat → Row) (b : Nat → Bool) :=
  ∀i,i≤n → Egress m n i (exit r i) (b i)

variable {x : Row} {m : Menu} {n k d j i t : Nat} {r : Nat → Row} {b : Nat → Bool}

theorem Reports.signal (g : Reports m n r b)
    (e : ∀ i<n,∀t,t≤121714 → r (period*i+12967+t)=run (r (period*i+12967)) t)
    (f : ∀t,r (period*n+12967+t)=run (r (period*n+12967)) t) : SignalsUntil r b n := by
  constructor
  · intro i hi t h
    have a := (g i (by omega)).wave hi h
    rwa [exit,Fir.view_run,view,←e i hi t h] at a
  intro t
  have a := (g n (by omega)).end.wave t
  rwa [exit,Fir.view_run,view,←f] at a

theorem Loaded.outputs (g : Loaded m n 0 x) :
    Reports m n (run x) (fun i => state m (x 0) (i+1)) := by
  intro i l
  obtain ⟨a,e⟩ := g.live l
  dsimp only
  rw [exit,run_add,←out_eq,state,←e]
  exact a.launch

theorem Loaded.signal (g : Loaded m n 0 x) :
    SignalsUntil (run x) (fun i => state m (x 0) (i+1)) n :=
  g.outputs.signal (fun _ _ _ _ => run_add ..) (fun _ => run_add ..)

theorem Loaded.past (g : Loaded m n 0 x) :
    Base x (-8800-7*↑(anchor n)) (100-10*↑(anchor n)) :=
  background (g.outputs n (by omega)).end.base

theorem Loaded.found (g : Loaded m n 0 x) :
    Oak.found (run x) t ↔ ∃k,k≤n ∧ t=anchor k+45 ∧ Oak.marked x k := by
  rw [g.signal.decode]
  constructor <;> rintro ⟨k,l,e,q⟩
  · exact ⟨k,l,e,(g.marked l).mpr q⟩
  exact ⟨k,l,e,(g.marked l).mp q⟩

theorem Loaded.reset (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k)
    (c : Strike d j) : Egress m n k (exit (edit x k d j) k) false := by
  let u := front (gate x k)
  have a := Ash.ready (Oak.launch (g.live l).1.prefix).1
  have e : (m k).use (gate x k 0)=true := (Cedar.transcript (g.live l).1.inputs 0).2.2.2.2.2.mp h
  rw [(Oak.launch (g.live l).1.prefix).2,e] at a
  have z := a.edited (by have := c.early;omega : d≤4320) c.stored
  rw [Ash.editView] at z
  have w : Pine.Below (Ash.edited u d j 12958) (-8688)
      (Ash.mount (port m n k)) := by
    intro i hi
    have a := z.2 (i+8689) (by omega)
    rw [view,view,show (-8689:Int)+(i+8689)=i by omega] at a
    exact a
  have v := Ash.guard w (s:=false) z.1
  dsimp only at v
  rw [Ash.edited,←Pine.afterEdit _ _ _ (by have := c.early;omega)] at v
  rw [crossing]
  exact v

theorem Loaded.pass (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k) (c : Strike d j)
    (a : Loaded m n i (edit x k d j (period*i)))
    (e : edit x k d j (period*i) 0=updated m (x 0) k i) :
    Egress m n i (exit (edit x k d j) i) (updated m (x 0) k (i+1)) := by
  rw [updated]
  split
  · subst i
    exact g.reset l h c
  rename_i p
  rw [exit,localOrbit _ _ _ _ _ _ p c (by decide),←out_eq,←e]
  exact a.launch

theorem Loaded.foothold (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k)
    (c : Strike d j) (p : i≤n) :
    Loaded m n i (edit x k d j (period*i)) ∧
    edit x k d j (period*i) 0=updated m (x 0) k i := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,edit,Alder.change,if_pos (by omega)]
    exact ⟨g,rfl⟩
  | succ i ih =>
    have b := ih (by omega)
    have v := (g.pass l h c b.1 b.2).land p
    rwa [atHome _ _ _ _ _ c] at v

theorem Loaded.veto (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k) (c : Strike d j) :
    SignalsUntil (edit x k d j) (fun i => updated m (x 0) k (i+1)) n := by
  apply Reports.signal (m:=m)
  · intro i p
    have q := g.foothold l h c p
    exact g.pass l h c q.1 q.2
  · exact fun _ _ _ f => exitOrbit _ _ _ _ _ _ c (by omega)
  exact fun _ => Pine.afterEdit _ _ _ (by have := c.early;unfold period;omega) _ _

theorem Loaded.later (g : Loaded m n 0 x) (l : k≤n) (h : Oak.marked x k)
    (c : Strike d j) (p : i≤n) (u : k<i) :
    Spruce.Window (Oak.window (edit x k d j (period*i))) (updated m (x 0) k (i+1)) := by
  have q := g.foothold l h c p
  rw [updated,if_neg (by omega),←q.2]
  exact q.1.inputs

end Rule30.HiddenTile.Oak
