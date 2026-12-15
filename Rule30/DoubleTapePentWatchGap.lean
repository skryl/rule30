import Rule30.DoubleTapePentWatch

/-! Two starts of ten-command operations must coincide if they are at most
4166 ticks apart. The first 779 input cells exclude all three short offsets. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

open Two.Feedback

def empty : Row := fun _ => false
def Site (x : Row) (p : Loop) (q : State) :=
  p.device.cost=10 ∧ Pins (shift x (-2)) 6566 (p.make empty) ∧ Mode x q

variable {x y : Row} {q r : State} {p u : Loop} {t : Nat}

theorem site (d : Down x (p.make y)) (m : Mode x q) (l : p.device.cost=10) : Site x p q := by
  refine ⟨l,?_,m⟩
  have e := p.preserve (n:=0) (x:=y) (y:=empty) (fun _ _ _ => by omega)
  exact fun i a b => (d i b).trans (e i (by unfold Loop.period;omega) b)

theorem Site.complete (a : Site x p q) :
    ∃ z, Down z (p.make empty) ∧ Mode z q ∧ ∀ j≥(-6568:Int),x j=z j := by
  let z : Row := fun j => if j< -2 then p.make empty (j+2) else x j
  refine ⟨z,?_,a.2.2.copy (fun _ e => if_neg (by omega)),?_⟩
  · intro i hi
    rw [shift,show z (i+ -2)=p.make empty (i+ -2+2) from if_pos (by omega),
      show i+ -2+2=i by omega]
  intro j lo
  unfold z
  split
  · have e := a.2.1 (j+2) (by omega) (by omega)
    rwa [shift,show j+2+ -2=j by omega] at e
  rfl

theorem Site.output (a : Site x p q) : Mode (run x 6566) (p.next q) := by
  obtain ⟨z,d,v,h⟩ := a.complete
  have u := (Loop.send (p:=p) d v).2.2
  rw [Loop.period,a.1] at u
  apply u.copy
  intro j hi
  have e := Ruler.same h 6566 (j-6566) (by omega)
  simpa [frame] using e

theorem aperture (d : Down x (p.make y)) (v : Mode x q) (l : p.device.cost=10) :
    Impact 464 (Five.Guarded.after x 1118 1582) y (p.next q) := by
  have a := p.device.run (Loop.released (p:=p) d v)
  change Five.Held (Recurrent.frame (port x 41) p.device.cost) (supply p.drift y)
    (p.device.action (label q)) at a
  rw [Loop.drift,l,at533,Three.Cards.recurrent_after,Five.Guarded.after_after] at a
  have h := opening (q:=p.next q) (d:=464) (y:=y) (by rw [Loop.next,encode_decode];exact a)
    (x:=Five.Guarded.after x (533+13*10) (781+19*10))
  rw [Five.Guarded.after_after] at h
  exact h

theorem Site.burst (a : Site x p q) :
    ∃ w, Burst w (p.next q) ∧ ∀ j≥(-4986:Int),run x 1118 (j-464)=w j := by
  obtain ⟨z,d,v,h⟩ := a.complete
  refine ⟨_,Watch.burst (aperture d v a.1),?_⟩
  intro j lo
  rw [Quad.shield,if_neg (by unfold Quad.cells;omega),Five.Guarded.after,shift,
    ← Ruler.same h _ _ (by omega),frame]
  congr 1
  omega

def lead := 2692317869269095034129695640404282401723293236812415714102174491022568720369129192995839864788909252624869650646414353240224899374261237276934268846393012816341827182650291095762033988844289865358996413166445503543978181697988770070498

set_option maxRecDepth 4000 in
private theorem inputs : Seal.check exitCodes lead=true := by decide +kernel

theorem Site.front (a : Site x p q) : Fits x (-781) 779 lead := by
  obtain ⟨z,d,_,e⟩ := a.complete
  have w := Seal.fixed d exit_safe inputs (n:=779) rfl
  exact fun i hi => (e _ (by omega)).trans (w _ hi)

private theorem overlap (k : Fin 3) :
    let d := 101*(k.val+1)
    ¬∀ i : Fin 12, lead.testBit (378+i.val)=(evolve lead d).testBit (378+i.val-d) :=
  by decide +revert +kernel

theorem Site.short (a : Site x p q) (b : Site (run x t) u r)
    (e : t=101 ∨ t=202 ∨ t=303) : False := by
  let k : Fin 3 := ⟨t/101-1,by omega⟩
  have l := overlap k
  dsimp only at l
  rw [show 101*(k.val+1)=t by dsimp [k]; omega] at l
  apply l
  intro i
  have h := b.front (378+i.val) (by omega)
  have s := (Seal.image.filled 781 lead).after t (378+i.val-t)
  have g : run x t (-781+↑(378+i.val:Nat))=
      run (Seal.image 781 lead) t (-781+↑(378+i.val:Nat)) := by
    apply light_cone
    intro j lo hi
    have z := a.front (j+781).toNat (by omega)
    rw [show (-781:Int)+↑(j+781).toNat=j by omega] at z
    exact z
  rw [frame,show -↑(781:Nat)+↑(378+i.val-t:Nat)+↑t= -781+↑(378+i.val:Nat) by omega] at s
  exact h.symm.trans (g.trans s)

theorem Site.gap (a : Site x p q) (b : Site (run x t) u r) (l : t≤4166) : t=0 := by
  obtain ⟨z,h,c⟩ := a.burst
  obtain ⟨v,i,d⟩ := b.burst
  have e : ∀ j≥(-820:Int), run z t j=v j := by
    intro j lo
    rw [←d _ (by omega),←run_add,Nat.add_comm,run_add]
    have eq : ∀ k≥(-4986:Int), z k=shift (run x 1118) (-464) k :=
      fun k hk => (c k hk).symm
    have w := Ruler.same eq t (j-t) (by omega)
    rwa [move,shift,frame,frame,Int.sub_add_cancel,show j-↑t+ -464+↑t=j-464 by omega] at w
  exact (h.gap i e).resolve_right (a.short b)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
