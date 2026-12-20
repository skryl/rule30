import Rule30.LampStopShuttleSwitchWrite

/-!
The ordinary run and the one-cell comparison use precisely the
same physical aperture and the same stationary word. Choosing which
cell to change is a test of causal influence. Neither the encoding
nor the ordinary computation makes such a choice.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {x : Row} {u : Commands} {b : Bool} {a w : Word}

theorem other (a : Word) (b : Bool) (w : Word) :
    Halts CTS.next CTS.halted (source (a++(!b)::w)) ↔
    ¬Halts CTS.next CTS.halted (source (a++b::w)) := by
  rw [halts,halts]
  cases b <;> simp [List.count_append] <;> omega

theorem Installed.choice (h : Installed x (a++b::w) u) :
    let t := tick a.length
    let p := run x t (site w.length u)
    let m := (queue w u).length
    stamp a b=t+216*index p b ∧ pos a b w u=cell p b m ∧
    t≤stamp a b ∧ stamp a b<base (a.length+1) := by
  dsimp only
  rw [h.fresh.2.2]
  have := lastLength (parity a) b
  refine ⟨?_,rfl,?_,?_⟩ <;> simp only [stamp,tick,base,wait] <;> omega

theorem Installed.substitute (h : Installed x (a++b::w) u) :
    let y := write x a b w u
    let t := stamp a b
    let j := pos a b w u
    let m := (a++b::w).length+1
    let c := source (a++b::w)
    let d := source (a++(!b)::w)
    run x (t-2) j=false ∧ run x (t-1) j=false ∧ run x t j=(!b) ∧
    (∀r<t,y r=run x r) ∧ (∀i,y t i≠run x t i ↔ i=j) ∧
    (∀r,t≤r → y r=run (flip (run x t) j) (r-t)) ∧
    display (run x) (16*m+u.length) m=Code.epoch c 3 ∧
    display y (16*m+u.length) m=Code.epoch d 3 ∧
    (∀r,pulse.fires (run x r) ↔ due m u≤r ∧
       (r-due m u)%17=0 ∧ Halts CTS.next CTS.halted c) ∧
    (∀r,pulse.fires (y r) ↔ due m u≤r ∧
       (r-due m u)%17=0 ∧ Halts CTS.next CTS.halted d) ∧
    ((∃r,pulse.fires (y r)) ↔ ¬pulse.eventually x) := by
  obtain ⟨d,e⟩ := h.updated
  refine ⟨h.generation.1,h.generation.2.1,h.generation.2.2,fun _ a => if_pos a,
          patchOnly _ _ _,fun _ a => if_neg (by omega),h.displayed,d,h.train,e,?_⟩
  constructor
  · rintro ⟨i,y⟩ ⟨j,o⟩
    exact (other a b w).mp (((e i).mp y).2.2) (((h.train j).mp o).2.2)
  intro q
  refine ⟨_,(e _).mpr ⟨Nat.le_refl _,by simp,(other a b w).mpr ?_⟩⟩
  exact fun halts => q ⟨_,(h.train _).mpr ⟨Nat.le_refl _,by simp,halts⟩⟩

end Rule30.LampStop.Shuttle.Switch
