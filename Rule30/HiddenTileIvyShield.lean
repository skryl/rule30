import Rule30.HiddenTileIvyAlarm

/-! Agreement below the guard for every tick, including in
the single-intervention histories. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Map Strike)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame)

def guard (x : Row) := view (run x 15977) (-15913)
def controls (m : Map) (y : Row) :=
  Willow.static (Twig.outMap id) (loader 16999 m y)
def phase (r : Nat → Row) : Nat → Row :=
  fun u => view (r (15977+u)) (-15913)
def Shield (r : Nat → Row) (y : Row) :=
  ∃w i,Twig.Follow (phase r) w y ∧ Twig.Result w i

variable {x y : Row} {i : Slot} {m : Map} {b : Bool} {d j : Nat}
variable {r s : Nat → Row}

theorem Home.guard (g : Home x i m y) : Twig.Ready (Ivy.guard x) i (controls m y) := by
  have e : Twig.guard (frame x 10)=Ivy.guard x := by
    funext k
    rw [Twig.guard,Twig.ten,Fir.view_run,←run_add,Ivy.guard,view,view,view]
    congr 1;omega
  have a := g.start.begin.ready
  rwa [e] at a

theorem Home.shield (g : Home x i m y) : Shield (run x) (controls m y) := by
  have a : phase (run x)=run (Ivy.guard x) := by
    funext k
    rw [phase,Ivy.guard,Fir.view_run,←run_add]
  rw [Shield,a]
  exact ⟨_,i,g.guard.normal,Twig.present _⟩

theorem Home.vetoShield (g : Home x (Willow.pair true b) m y) (h : Strike d j) :
    Shield (Twig.change x d j) (controls m y) := by
  have a : phase (Twig.change x d j)=Reed.history (Ivy.guard x) d j := by
    funext k
    rw [phase,Twig.change,Ivy.guard,Fir.view_history,Alder.resume]
  rw [Shield,a]
  exact ⟨_,Willow.pair false b,g.guard.edits _ _,Twig.changed h⟩

theorem Shield.same (g : Shield r y) (h : Shield s y) (u : Nat) (l : u≤7376) :
    LeftEq (phase r u) (phase s u) := by
  obtain ⟨w,i,p,c⟩ := g
  obtain ⟨v,j,q,b⟩ := h
  have upper (t : Nat) (a : t≤7376) (k : Int) (z : -7376+↑t≤k) (e : k<0) :
      phase r t k=phase s t k := by
    have e1 := c.common t a (-1-k).toNat
    have e2 := b.common t a (-1-k).toNat
    rw [show (-1:Int)-↑(-1-k).toNat=k by omega] at e1 e2
    rw [p.agree _ _ z (by omega),q.agree _ _ z (by omega),e1,e2]
  induction u with
  | zero =>
    intro k e
    by_cases a : k< -7376
    · rw [p.lower k a,q.lower k a]
    exact upper 0 l k (by omega) e
  | succ u ih =>
    intro k e
    by_cases a : -7376+↑(u+1)≤k
    · exact upper _ l _ a e
    have f : phase r u (k+1)=phase s u (k+1) := by
      by_cases z : k+1<0
      · exact ih (by omega) _ z
      rw [show u=7375 by omega,show k+1=0 by omega,p.agree _ _ (by decide) (by decide),
        q.agree _ _ (by decide) (by decide),c.edge,b.edge]
    rw [p.step _ (by omega) _ e,q.step _ (by omega) _ e,Rule30.step,Rule30.step,
      ih (by omega) _ (by omega),ih (by omega) _ e,f]

end Rule30.HiddenTile.Ivy
