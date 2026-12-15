import Rule30.TwoSixValveMuxMove

/-!
An operational port contains only the skewed phase field.
The old phase field occurs on the proof side of the simulation.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Pipe (Port)

def PortRel (s : Board) (u v : Port) :=
  u.width=v.width ∧ u.now=v.now ∧ Clock s u v.phase

def Write (s : Board) (u : Port) (lag d : Nat) (v : Port) :=
  ∃ z, Scout.Found s (u.width+6) z ∧
    let b := max (u.now+lag) z.now
    let x := fun k => Scout.taps s z (b+k)
    ∃ n, Boot.First (compare x u.phase u.width d) n ∧
      v=⟨u.width+3,fresh x u.phase u.width (n+3),b+n+3⟩

variable {s : Board} {u v p q f : Port} {r r' : Tape} {lag d : Nat}

theorem Move.unique (a : Move s u r lag d v r') {t : Tape}
    (b : Move s u r lag d f t) : v=f ∧ r'=t := by
  obtain ⟨z,e,n,x,l,y⟩ := a
  obtain ⟨w,g,k,j,m,b⟩ := b
  rw [e.unique g] at x l y
  have a : n=k := Nat.le_antisymm (x.bound j.1) (j.bound x.1)
  rw [a] at l y
  exact ⟨l.trans m.symm,y.trans b.symm⟩

theorem Write.forward (h : Calibrated s) (e : PortRel s u p) (g : Scout.Move s u lag d v) :
    ∃ q, Write s p lag d q ∧ PortRel s v q := by
  obtain ⟨r,⟨z,f,n,x,y,rfl⟩,l⟩ := e.2.2.next h g
  obtain ⟨a,b,_⟩ := e
  unfold Write
  rw [←a,←b]
  refine ⟨_,⟨_,f,n,x,rfl⟩,?_,?_,l⟩ <;> rw [y] <;> rfl

theorem Write.back (h : Calibrated s) (e : PortRel s u p) (g : Write s p lag d q) :
    ∃ v, Scout.Move s u lag d v ∧ PortRel s v q := by
  unfold Write at g
  rw [←e.1,←e.2.1] at g
  obtain ⟨z,f,n,x,rfl⟩ := g
  let b := max (u.now+lag) z.now
  let y := fresh (fun k => Scout.taps s z (b+k)) p.phase u.width (n+3)
  have m : Move s u p.phase lag d (Scout.join s z u (b+n)) y := ⟨_,f,n,x,rfl,rfl⟩
  have a := m.old h e.2.2
  obtain ⟨q,l,t⟩ := e.2.2.next h a
  rw [←(m.unique l).2] at t
  exact ⟨_,a,rfl,rfl,t⟩

inductive Pass (s : Board) : Port → List Nat → Port → Prop where
  | nil (u : Port) : Pass s u [] u
  | cons {u v z : Port} {d : Nat} {ds : List Nat} :
      Write s u 0 d v → Pass s v ds z → Pass s u (d::ds) z

variable {ds : List Nat}

theorem Pass.forward (h : Calibrated s) (e : PortRel s u p) (g : Scout.Pass s u ds v) :
    ∃ q, Pass s p ds q ∧ PortRel s v q := by
  induction g generalizing p with
  | nil => exact ⟨_,.nil _,e⟩
  | cons x _ ih =>
    obtain ⟨_,y,t⟩ := Write.forward h e x
    obtain ⟨_,z,l⟩ := ih t
    exact ⟨_,.cons y z,l⟩

theorem Pass.back (h : Calibrated s) (e : PortRel s u p) (g : Pass s p ds q) :
    ∃ v, Scout.Pass s u ds v ∧ PortRel s v q := by
  induction g generalizing u with
  | nil => exact ⟨_,.nil _,e⟩
  | cons x _ ih =>
    obtain ⟨_,y,t⟩ := Write.back h e x
    obtain ⟨_,z,l⟩ := ih t
    exact ⟨_,.cons y z,l⟩

theorem PortRel.listen {z : Scout.Line} (e : PortRel s u p) :
    Scout.Listen s u z ↔ Scout.Listen s p z := by
  rw [Scout.Listen,Scout.Listen,e.1,e.2.1]

theorem PortRel.value {z : Scout.Line} {o j : Nat} (e : PortRel s u p) :
    Scout.letter s u z o j=Scout.letter s p z o j := by
  simp only [Scout.letter,Scout.raw,Scout.buffer,e.1,e.2.1]

theorem PortRel.next {z : Scout.Line} {o j k : Nat} (e : PortRel s u p) :
    Scout.next s u z o j k=Scout.next s p z o j k := by
  rw [Scout.next,Scout.next,e.value]

end Rule30.Two.Six.Valve.Mux
