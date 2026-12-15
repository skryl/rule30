import Rule30.HiddenTileYewFuse

/-! With an occupied suffix the earlier stored contact is isolated
at a known depth. All material between it and the new launch is
blank. The suffix can contain arbitrarily many raw writes. -/
namespace Rule30.HiddenTile.Yew
open Routing.Op (Pins)
open Difference.Pivot.Port (Card)

def rack (q : Card) (cs : List Bool) := address q cs+21660
def Full (cs : List Bool) := ∀b,b∈cs → b=true

variable {x y : Row} {b : Bool} {q : Card} {cs : List Bool} {j : Int}

theorem rack.low (q : Card) (cs : List Bool) : rack q cs< -32 := by
  have a := (ground.ready q (true::cs)).distinct (ground.ready q (false::cs))
  unfold rack
  omega

theorem Full.keep (f : Full cs) (e : j< -↑(size cs.length))
    (g : ∀i,j≤i → i<0 → x i=ground q cs i) :
    ∀i,j+↑(spanRays cs)+21660≤i → i<0 → outlet (collect x cs) i=false := by
  induction cs generalizing x j with
  | nil =>
    let z := graft x (ground q [])
    have h : Entry z (x 0) q blank := ⟨rfl,fun i l => if_pos l⟩
    intro i l a
    rw [show false=outlet z i by exact (h.emits.1 _ a).symm,collect,
      outlet,outlet,Fir.view,Fir.view]
    apply light_cone
    intro k lo _
    rw [spanRays] at l
    unfold z graft
    split
    · exact g _ (by omega) (by assumption)
    rfl
  | cons b cs ih =>
    have s := f b (by simp)
    subst b
    let n := loc cs
    let w := (-j-↑(stride n)-1).toNat
    rw [List.length_cons,size] at e
    change j< -↑(width n (reserve (size cs.length))) at e
    have z : Loaded x (x 0) (stamp true) n w (ground q cs) := by
      refine ⟨rfl,?_⟩
      intro i l h
      exact g _ (by unfold w width stride at *;omega) h
    have a := z.sends
    rw [stamp.use] at a
    have l : j+↑(stride n)< -↑(size cs.length) := by
      unfold width reserve stride at *;omega
    have c : ∀i,j+↑(stride n)≤i → i<0 → pass x n true i=ground q cs i := by
      intro i p h
      by_cases u : i= -1
      · rw [u,pass,a.arrive.2.1,ground.top]
      exact a.early i (by unfold w;omega) (by omega)
    rw [collect,spanRays,Int.natCast_add,←Int.add_assoc]
    exact ih (fun b m => f b (by simp [m])) l c

theorem Ready.empty (a : Ready x q (true::cs)) (f : Full cs) :
    Stored (outlet (collect x (true::cs))) (rack q cs) false := by
  have h : ∀i,tap q cs≤i → i<0 → pass x (loc cs) true i=ground q cs i := by
    intro i l p
    by_cases z : i= -1
    · rw [z,pass,a.sends.arrive.2.1,ground.top]
    exact a.sends.early i (by have := (tap.edge q cs).1;omega) (by omega)
  have v := f.keep (by have := (tap.edge q cs).2.1;omega) h
  exact ⟨v _ (Int.le_refl _) (by have := rack.low q cs;unfold rack address at *;omega),fun i l => v _ (Int.le_of_lt l)⟩

theorem Ready.last (a : Ready x q []) :
    Pins x 21660 (panel q blank) := by
  intro i l h
  exact a i (by rw [List.length_nil,size];omega) h

theorem Ready.bit (a : Ready x q (b::cs)) (f : Full cs) :
    Stored (outlet (collect x (b::cs))) (rack q cs) (!b) := by
  cases b
  · have g := ground.ready q (true::cs)
    have u := g.empty f
    obtain ⟨e,l⟩ := g.distinct a
    have z := e.release (by omega) a.done.last
    refine ⟨?_,?_⟩
    · exact (by decide : ∀a b : Bool,a=false → a≠b → b=(!false)) _ _ u.1 z.2.1
    intro i p h
    exact (z.2.2 i p h).symm.trans (u.2 _ p h)
  exact a.empty f

end Rule30.HiddenTile.Yew
