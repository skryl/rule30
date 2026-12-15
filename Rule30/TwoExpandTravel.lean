import Rule30.TwoExpandLine

/-! The sparse initial condition is preserved under motion. The
station can change labels only on an actual pulse at its site. -/
namespace Rule30.Two.Expand.Echo.Line
variable {Q : Type} {a : Q → Order Q} {s : State Q} {q : Q} {n t u : Nat}

def ruler (t : Nat) : Int := ((t+4)/5:Nat)

def scene (q : Q) (t : Nat) (x : Int) (z : Pulse) : World Q :=
  ⟨point 0 (q,phase t),point (ruler t) (spin t),point x z⟩

theorem fires (a : Q → Order Q) (q : Q) (t : Nat) (x : Int) (z : Pulse) :
    alarm a (scene q t x z) ↔ x=0 ∧ a q=.halt := by
  by_cases e : x=0
  · simp [alarm,scene,point,e]
  simp [alarm,scene,point,e,Ne.symm e]

theorem phase_succ (t : Nat) : phase ((phase t).val+1)=phase (t+1) := by
  apply Fin.ext
  simp only [phase];omega

theorem spin_succ (t : Nat) : spin ((spin t).val+1)=spin (t+1) := by
  apply Fin.ext
  simp only [spin];omega

theorem beat_succ (t : Nat) : beat ((beat t).val+1)=beat (t+1) := by
  apply Fin.ext
  simp only [beat];omega

variable {x : Int} {z : Pulse}

theorem clock (q : Q) (a : Q → Order Q) (t : Nat) (x : Int) (z : Pulse) :
    (update a (scene q t x z)).control=
      point 0 (if x=0 then next (a q) q t else q,phase (t+1)) := by
  rw [show (0:Int)=0+Dir.stay.dx by rfl]
  simp only [update]
  apply collect_one
  · by_cases e : x=0
    · subst x
      simp [controller,World.read,scene,point,phase_succ,next,phase,Dir.dx]
    simp [controller,World.read,scene,point,phase_succ,e,Ne.symm e,Dir.dx]
  intro j e
  simp [controller,World.read,scene,point,e]

theorem wall (q : Q) (a : Q → Order Q) (t : Nat) (x : Int) (z : Pulse) :
    (update a (scene q t x z)).mirror=point (ruler (t+1)) (spin (t+1)) := by
  let d : Dir := if (spin t).val=0 then .east else .stay
  have e : ruler (t+1)=ruler t+d.dx := by
    simp only [d,spin,ruler]
    split <;> simp only [Dir.dx] <;> omega
  rw [e]
  simp only [update]
  apply collect_one
  · simp [reflect,World.read,scene,point,spin_succ,d]
  intro j h
  simp [reflect,World.read,scene,point,h]

theorem travel (a : Q → Order Q) (q : Q) (t : Nat) (x : Int) (z : Pulse)
    {d : Dir} {u : Pulse} (h : send a ((scene q t x z).read x)=some (d,u)) :
    update a (scene q t x z)=
      scene (if x=0 then next (a q) q t else q) (t+1) (x+d.dx) u := by
  have f : (update a (scene q t x z)).pulse=point (x+d.dx) u := by
    simp only [update]
    apply collect_one
    · exact h
    intro j v
    simp [send,World.read,scene,point,v]
  have c := clock q a t x z
  have w := wall q a t x z
  simp only [update,scene] at *
  rw [f,c,w]

theorem depart (a : Q → Order Q) (q : Q) (t : Nat) (z : Pulse) (h : a q≠.halt) :
    update a (scene q t 0 z)=scene (next (a q) q t) (t+1) 1 (.out (speed (a q) t)) := by
  rw [travel a q t 0 z (d:=.east) (u:=.out (speed (a q) t))]
  · rfl
  cases e : a q <;> simp [e,send,scene,point,World.read,speed,phase] at *

theorem east (a : Q → Order Q) (q : Q) (t : Nat) (x : Int) (z : Pulse) (v : x≠0)
    (e : z=.start ∨ ((∃ f,z=.out f) ∧ x≠ruler t)) :
    update a (scene q t x z)=scene q (t+1) (x+1) z := by
  rw [travel a q t x z (d:=.east) (u:=z),if_neg v];rfl
  rcases e with rfl|⟨⟨_,rfl⟩,d⟩ <;> simp_all [send,scene,point,World.read]

end Rule30.Two.Expand.Echo.Line
