import Rule30.DoubleTapeRemoteBeatReport

/-! Two sites farther east the first eleven bits of the arriving marker
end in a six-sample word absent from the background. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open HiddenTile.Elm
variable {x : Row} {T m t : Nat}

def tip (t : Nat) := (47860:Nat).testBit (t+5)

theorem arrive (h : Lane .left x 0 0) (l : 0<m) (r : t≤820*m-31) :
    run x t (2+offset m)=if t<820*m-41 then bit (95+offset m+10*↑t+2)
      else tip (t-(820*m-41)) := by
  obtain ⟨j,u,rfl,f⟩ : ∃j u,t=41*j+u ∧ u<41 := ⟨t/41,t%41,by omega,by omega⟩
  let a : Int := -47*↑j
  let p : Int := 2+offset m-↑(41*j:Nat)
  let y := frame x (41*j)
  have v : Lane .left y (41*j) a := by
    have z := (h.left j).1
    simpa [a,y] using z
  have w : run x (41*j+u) (2+offset m)=run y u p := by
    have e : y=shift (run x (41*j)) (41*j) := rfl
    rw [e,translated,←run_add,shift]
    congr 1
    unfold p
    omega
  rw [w]
  split
  · rw [Slab.quiet v f (Or.inl (by unfold p a offset;omega))]
    exact bit.same (by unfold p a;omega)
  have e := Slab.exposed v u (49-u) (by omega)
  rw [frame,show a-47+↑(49-u:Nat)+↑u=p by unfold p a offset;omega] at e
  rw [e,show 41*j+u-(820*m-41)=u by omega]
  exact (show ∀ t : Fin 11, (evolve 12276929368457721174388 t.val).testBit (49-t.val)=tip t.val
    by decide +kernel) ⟨u,by omega⟩

theorem exact (h : Terminal x T false) (large : index T≤m) (r : t≤date T m-31) :
    run (column x m) t 2=if t<date T m-41 then bit (phaseAt T m+10*↑t+2)
      else tip (t-(date T m-41)) := by
  have pos : 0<m := by unfold index at large;omega
  unfold date at *
  by_cases g : t<T+78
  · rw [if_pos (by omega)]
    exact before h large g 2
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [late,shift,arrive h.lane pos (by omega)]
  split <;> split
  · apply bit.same;unfold phaseAt site origin offset;omega
  · omega
  · omega
  rw [show T+78+u-(T+78+820*m-41)=u-(820*m-41) by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
