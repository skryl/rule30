import Rule30.HiddenTileIvyStage

/-! A literal first turn and arbitrarily many ordinary returns.
The command stream and the timing are unchanged. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot encode)
open Twig (Map Feed Strike state)
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)
open Fir (view)

def Starts (x : Row) (f : Feed) (i : Slot) :=
  LeftEq x (supply f 0) ∧ Packet.Has x 0 8 (code i)
def Mounted (x : Row) (f : Feed) (i : Slot) := Starts (machine x) f i

variable {x y : Row} {r : Nat → Row} {m : Map} {i : Slot} {b : Bool}
  {d j k t : Nat} {f : Feed}

theorem Stage.early (g : Stage x i m y) (l : t<15977) :
    run x t probe=run (turn m y) t probe :=
  light_cone (fun _ _ _ => g.base _ (by unfold probe at *;omega))

theorem Stage.round (g : Stage x i m y) : Round (run x) i m y :=
  ⟨fun _ => g.early,g.shield,fun _ _ _ => run_add ..,g.fly⟩

theorem Stage.edited (g : Stage x (Willow.pair true b) m y) (v : Strike d j) :
    Round (Twig.change x d j) (Willow.pair false b) m y := by
  refine ⟨?_,g.filter v,?_,g.veto v⟩
  · intro u l
    rw [Twig.change,Alder.change,if_pos (by omega),g.early l]
  intro u l t
  exact Pine.afterEdit _ _ _ (by
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega : 15977+d≤u) _ _

theorem deliver (g : Round r i m y) : Held (r period) y (encode (m i)) := by
  have a := g.fly.moved
  have e : view (run (departure r) (1446+10*16999)) (↑(16999:Nat)-1023)=r period := by
    funext j
    rw [departure,Fir.view_run,←g.later _ (by decide),view,view,period]
    congr 1;omega
  rwa [e] at a

theorem Starts.first (g : Starts x f i) : Stage x i (f 0) (supply f 1) := by
  have a := g.1.trans (installed f 0)
  refine ⟨a,?_⟩
  exact enter (y:=Twig.core (controls (f 0) (supply f 1))) a g.2

theorem Starts.after (g : Starts x f i) (l : 0<k) :
    Aligned (orbit x k) f k (state f 0 i k) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  have h : Aligned (run x period) f 1 (f 0 i) := deliver g.first.round
  rw [Twig.state.add,orbit,Nat.mul_add,Nat.mul_one,run_add]
  exact h.after u

theorem Starts.stage (g : Starts x f i) (k : Nat) :
    Stage (orbit x k) (state f 0 i k) (f k) (supply f (k+1)) := by
  by_cases l : k=0
  · subst k;exact g.first
  have h := (g.after (show 0<k by omega)).ready
  exact ⟨h.base,h.start.begin⟩

theorem Starts.scheduled (g : Starts x f i) : Schedule (run x) f 0 (state f 0 i) := by
  intro k
  rw [Nat.zero_add]
  exact ⟨run (orbit x k),(g.stage k).round,fun t _ => by rw [run_add,orbit]⟩

end Rule30.HiddenTile.Ivy.Literal
