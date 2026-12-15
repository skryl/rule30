import Rule30.DoubleTapeSeal

/-! A three-phase trit program can never contain this input prefix of a
larger controller. The last test looks forward to the next trit card. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

open Three

def cold (w b : Nat) :=
  ∀ p : Fin 101, ¬∀ i : Fin 19, w.testBit (b+i.val)=bit (p.val+i.val)

def late (w : Nat) :=
  ∀ d : Fin 134, ¬∀ i : Fin 14,
    (evolve w d.val).testBit (137-d.val+i.val)=stock 0 (-150+i.val)

def Valid (w : Nat) : Prop := cold w 106 ∧ cold w 151 ∧ late w

instance (w : Nat) : Decidable (Valid w) := by unfold Valid cold late;infer_instance

variable {x : Row} {t w i : Nat} {s : Three.Script} {q : Three.State} {k : Three.Key}

private theorem exclude (f : Fits (run x t) (-287) 285 w) {b : Nat} (l : b≤266)
    (c : cold w b) (e : ∀ j : Int, -287+↑b≤j → j< -287+↑b+19 →
      run x t j=stock t (j-↑t)) : False := by
  let p := (95+(-287+(b:Int))+10*t)%101
  apply c ⟨p.toNat,by unfold p;omega⟩
  intro j
  have h := f (b+j.val) (by omega)
  rw [e _ (by omega) (by omega),stock] at h
  refine h.symm.trans (bit.same ?_)
  dsimp [p]
  omega

private theorem first (d : Drive x k) (lt : t≤134) (c : cold w 106)
    (f : Fits (run x t) (-287) 285 w) : False := by
  apply exclude f (by decide : 106≤266) c
  intro j lo hi
  have e := shield.high x t (j-↑t) (by omega)
  rw [frame,Int.sub_add_cancel] at e
  rw [e,←Nat.zero_add t,←phase,Nat.zero_add]
  exact light_cone (fun _ _ _ => d.pre _ (by omega))

private theorem middle (d : Drive x k) (h : Mode x q) (lo : 134<t) (hi : t≤270)
    (c : cold w 151) (f : Fits (run x t) (-287) 285 w) : False := by
  apply exclude f (by decide : 151≤266) c
  intro j jl jh
  have a := (Three.params k q).1
  have b : 3606≤10*Three.start k q+9*Three.lag k q :=
    (show ∀ u v, 3606≤10*Three.start u v+9*Three.lag u v by decide) _ _
  let m := (t-Three.lag k q)/10+1
  have v := ((d.first h).1.right m).2 (t-Three.lag k q) (by unfold m;omega)
    (j-↑t) (by unfold m;omega)
  rw [←Ruler.add,show Three.lag k q+(t-Three.lag k q)=t by omega,
    ←shield.high _ _ _ (by omega),frame,Int.sub_add_cancel] at v
  exact v

private theorem final (d : Drive (run x t) k) (hi : t≤133)
    (c : late w) (f : Fits x (-287) 285 w) : False := by
  apply c ⟨t,by omega⟩
  intro i
  have h := (image.filled 287 w).after t (137-t+i.val)
  rw [show -↑(287:Nat)+↑(137-t+i.val:Nat)= -150+↑i.val-↑t by omega] at h
  have e : frame (image 287 w) t (-150+↑i.val-↑t)=frame x t (-150+↑i.val-↑t) := by
    apply light_cone
    intro j a b
    have z := f (j+287).toNat (by omega)
    rw [show (-287:Int)+↑(j+287).toNat=j by omega] at z
    exact z.symm
  rw [e,frame,Int.sub_add_cancel,d _ (by omega) (by omega),Three.card,if_pos (by omega)] at h
  exact h.symm

theorem absent (h : Three.Live x s i q) (lt : t<404) (v : Valid w) :
    ¬Fits (run x t) (-287) 285 w := by
  intro f
  by_cases a : t≤134
  · exact first h.lower.drive a v.1 f
  by_cases b : t≤270
  · exact middle h.lower.drive h.2 (by omega) b v.2.1 f
  have e := h.next.lower.drive
  rw [show 404=t+(404-t) by omega,run_add] at e
  exact final e (by omega) v.2.2 f

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
