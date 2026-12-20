import Rule30.GridRevisitPhaseWheelCompiler
import Rule30.GridRevisitPhaseWheelInput

/-!
A list of middle-plate selections executes in a single shared tape.
Every two-bit operation fits the very same time and space schedule,
even when its input comes from a preceding computation on this orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past base)

def block (x : Op) (j : Int) (w : Row) :=
  placePart .first j (placePart x.part (j-315) (placePart .third (j-624) w))
def tape (j : Int) : List Op → Row → Row
  | [],w => w
  | x::v,w => block x j (tape (j-935) v w)
def west (D : Nat) (v : List Op) := tape (origin D v.length) v (receiver D 0)
def steps (v : List Op) := 2647*v.length+6106
def install (i : Fin 4) (v : List Op) := launch (west (steps v) v) (origin (steps v) v.length) i

variable {z w : Row} {j b : Int} {i : Fin 4} {D t : Nat} {x : Op} {v : List Op}

theorem Op.src (x : Op) : x.part.src=.b := by cases x <;> rfl
theorem Op.dst (x : Op) : x.part.dst=.c := by cases x <;> rfl
theorem Op.cost (x : Op) : x.part.cost=885 := by cases x <;> rfl
theorem Op.port (x : Op) (j : Int) : x.part.port (j-315)=j-624 := by
  rw [Part.port,x.cost]
  omega

theorem step (h : Edge z j .a i) (u : ∀r,r<j → z r=block x j w r) :
    Edge (run z 2647) (j-935) .a (x.apply i) ∧
    ∀r,r<j-935 → run z 2647 r=w r := by
  unfold block at u
  obtain ⟨a,b⟩ := pass (a:=.first) h u
  rw [show Part.first.port j=j-315 by simp only [Part.port,Part.cost];omega] at a b
  obtain ⟨c,d⟩ := pass (a:=x.part) (by rw [x.src];exact a) b
  rw [x.dst] at c
  rw [x.port,x.cost,←run_add] at c d
  obtain ⟨e,f⟩ := pass (a:=.third) c d
  rw [show Part.third.port (j-624)=j-935 by simp only [Part.port,Part.cost];omega,←run_add] at e f
  exact ⟨e,f⟩

theorem flow (h : Edge z j .a i) (u : ∀r,r<j → z r=tape j v w r) :
    Edge (run z (2647*v.length)) (j-935*↑v.length) .a (execute v i) ∧
    ∀r,r<j-935*↑v.length → run z (2647*v.length) r=w r := by
  induction v generalizing z j i with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨h,u⟩
  | cons x v ih =>
    simp only [tape] at u
    obtain ⟨a,b⟩ := step h u
    rw [List.length_cons,show 2647*(v.length+1)=2647+2647*v.length by omega,run_add,
      show j-935*↑(v.length+1:Nat)=j-935-935*↑v.length by omega]
    exact ih a b

theorem transform (f : Fin 4 → Fin 4) (h : Edge z j .a i)
    (u : ∀r,r<j → z r=tape j (compile f) w r) :
    Edge (run z 21176) (j-7480) .a (f i) ∧
    ∀r,r<j-7480 → run z 21176 r=w r := by
  have g := flow h u
  rw [size,correct] at g
  exact g

theorem tape_append (j : Int) (u v : List Op) (w : Row) :
    tape j (u++v) w=tape j u (tape (j-935*↑u.length) v w) := by
  induction u generalizing j with
  | nil => simp [tape]
  | cons x u ih =>
    rw [List.cons_append,tape,tape,ih,List.length_cons,
      show j-935*↑(u.length+1:Nat)=j-935-935*↑u.length by omega]

theorem through (i : Fin 4) (u v : List Op) :
    let D := steps (u++v)
    let y := run (install i (u++v)) (2647*u.length)
    Edge y (origin D v.length) .a (execute u i) ∧
    ∀r,r<origin D v.length → y r=west D v r := by
  let D := steps (u++v)
  obtain ⟨a,b⟩ := starts (west D (u++v)) (origin D (u++v).length) i
  conv at b => intro r l; rhs; rw [west,tape_append]
  have g := flow a b
  rw [show origin D (u++v).length-935*↑u.length=origin D v.length by
    rw [List.length_append];unfold origin;omega] at g
  exact g

theorem trigger (q : 2647*v.length+6106+t=D)
    (h : Edge (run z t) (origin D v.length) .a i)
    (w : ∀r,r<origin D v.length → run z t r=west D v r) (s : Nat) :
    detector.fires (run z s) ↔ s=Dock.date D ∧ execute v i=1 := by
  unfold west at w
  obtain ⟨a,b⟩ := flow h w
  rw [←run_add,show origin D v.length-935*↑v.length=origin D 0 by unfold origin;omega] at a b
  have p := detect (t:=t+2647*v.length) (n:=0) (by omega) a b s
  rw [show advance (execute v i) 0=execute v i by
    exact (by decide : ∀k,advance k 0=k) _] at p
  exact p

theorem fires (i : Fin 4) (v : List Op) (s : Nat) :
    detector.fires (run (install i v) s) ↔ s=Dock.date (steps v) ∧ execute v i=1 := by
  obtain ⟨a,b⟩ := starts (west (steps v) v) (origin (steps v) v.length) i
  exact trigger (v:=v) (t:=0) rfl a b s

theorem all_maps (f : Fin 4 → Fin 4) (i : Fin 4) (s : Nat) :
    detector.fires (run (install i (compile f)) s) ↔
    s=Dock.date 27282 ∧ f i=1 := by
  rw [fires,correct,steps,size]

theorem block_finite (x : Op) (h : Past w b) (l : b≤j-935) :
    Past (block x j w) (b-4*2647) := by
  have c := placePart_finite (a:=.third) (j:=j-624) h (by simp only [Part.port,Part.cost];omega)
  have d := placePart_finite (a:=x.part) (j:=j-315) c (by rw [x.port];omega)
  have e := placePart_finite (a:=.first) (j:=j) d (by rw [x.cost];simp only [Part.port,Part.cost];omega)
  rw [x.cost,show b-4*↑Part.third.cost-4*↑(885:Nat)-4*↑Part.first.cost=
    b-4*2647 by simp only [Part.cost];omega] at e
  exact e

theorem tape_finite (v : List Op) (h : Past w b) (l : b≤j-935*↑v.length) :
    Past (tape j v w) (b-4*↑(2647*v.length:Nat)) := by
  induction v generalizing j with
  | nil => simpa [tape]
  | cons x v ih =>
    rw [List.length_cons] at l
    rw [tape,List.length_cons,show b-4*↑(2647*(v.length+1):Nat)=
      b-4*↑(2647*v.length:Nat)-4*2647 by omega]
    exact block_finite x (ih (j:=j-935) (by omega)) (by omega)

theorem west_finite (D : Nat) (v : List Op) : Past (west D v) (limit D v.length) := by
  have l : limit D 0≤origin D v.length-935*↑v.length := by
    unfold limit origin base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
      HiddenTile.Buffer.center
    omega
  rw [show limit D v.length=limit D 0-4*↑(2647*v.length:Nat) by unfold limit;omega]
  exact tape_finite v (exterior D 0) l

theorem fixed (i : Fin 4) (v : List Op) :
    let D := steps v
    Past (install i v) (limit D v.length) ∧
    ∀r,origin D v.length+122≤r → install i v r=false := by
  let D := steps v
  refine ⟨?_,silent _ _ _⟩
  intro r h
  have l : limit D v.length≤origin D v.length := by
    unfold limit origin base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
      HiddenTile.Buffer.center
    omega
  change r<limit D v.length at h
  rw [install,(starts _ _ _).2 r (show r<origin D v.length by omega)]
  exact west_finite D v _ h

end Rule30.Grid.Revisit.PhaseCounter.Wheel
