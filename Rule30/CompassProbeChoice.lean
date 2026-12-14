import Rule30.CompassProbeLink

/-!
A single earlier write controls a delayed physical XOR. In one
run the later target holds. In the other the same ray toggles
between the same two ticks. The old target may vary independently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

variable {x y z : Row} {n m d e s u : Nat}

theorem Above.change (h : Above y x u) (a b : Nat) :
    (raw y m u a ^^ raw y m u b)=(raw x m u a ^^ raw x m u b) := by
  have eq (t : Nat) : raw y m u t=raw x m u t ↔ y (loc u)=x (loc u) := by
    rw [raw.view,raw.view,launch,launch,← add,← add,h.parity]
  exact (show ∀ i j k l : Bool, (i=k ↔ j=l) → (i ^^ j)=(k ^^ l) by decide)
    _ _ _ _ ((eq a).trans (eq b).symm)

theorem Lead.idle (a : Lead (launch x m) e) (lo : s≤u) (hi : u<e) :
    raw x m u (wait s)=label u ∧ raw x m u (wait s+5)=label u := by
  have g (k : Nat) (h : 10*k≤u+10) : raw x m u (5*k)=label u := by
    rw [raw.view,label]
    calc
      frame (launch x m) (5*k) (loc u)=frame rail (5*k) (loc u) :=
        cone (fun j l b => a.right _ (by unfold loc at *;omega) (by unfold loc at b;omega))
      _=rail (loc u) := by rw [rail.period]
  rw [show wait s+5=5*(2*(s/20)+1) by unfold wait;omega,
    show wait s=5*(2*(s/20)) by unfold wait;omega]
  exact ⟨g _ (by omega),g _ (by omega)⟩

theorem Lead.hold (a : Lead (launch x m) e) (lo : s≤u) (hi : u<e)
    (h : Above y x u) :
    written y m s u=raw y m u (wait s) := by
  obtain ⟨r,t⟩ := a.idle lo hi
  have g := h.change (m:=m) (wait s+5) (wait s)
  rw [r,t] at g
  exact (show ∀ i j k : Bool, (i ^^ j)=(k ^^ k) → i=j by decide) _ _ _ g

theorem Pass.toggle (a : Pass y m s u) :
    written y m s u=(!raw y m u (wait s)) := by
  rw [a.write,a.read _ (by have := a.near;omega) (by omega)]

theorem Above.earlier (h : Above z y u) (l : s<u) :
    Above z y s ∧ z (loc s)=y (loc s) :=
  ⟨fun j p => h j (by unfold loc at *;omega),h _ (by unfold loc;omega)⟩

theorem Above.combine (h : Above z y s) (g : Above y x s) : Above z x s :=
  fun _ p => (h _ p).trans (g _ p)

def Selects (x : Row) (n d s m u : Nat) (y : Row) :=
  Pass y n d s ∧
  written y m s u=(raw y m u (wait s) ^^ (written y n d s ^^ written x n d s))

theorem enables (a : Lead (launch x n) d) (r : Rightmost y x (loc s))
    (l : s=target (launch x n) d) (b : Lead (launch x m) e) (p : s+4<e) :
    let u := target (launch y m) s
    Pass y m s u ∧
    (∀ z, Above z x u → Selects x n d s m u z) ∧
    (∀ z, Above z y u → Pass z m s u ∧ Selects x n d s m u z) := by
  have c := shifted (front r (32*m)) (x:=launch x m) (y:=launch y m) b (by omega)
  have g : Above y x s := r.2
  let u := target (launch y m) s
  have q : s+2≤u ∧ u≤s+4 := target.bounds ..
  refine ⟨c.pass,?_,?_⟩
  · intro z h
    obtain ⟨i,j⟩ := h.earlier (s:=s) (by omega)
    refine ⟨?_,?_⟩
    · have k := i
      rw [l] at k ⊢
      exact k.pass a
    rw [b.hold (by omega) (by omega) h,i.output.mpr j]
    simp
  intro z h
  obtain ⟨i,j⟩ := h.earlier (s:=s) (by omega)
  have v := h.pass c
  have k := i.combine g
  refine ⟨v,?_,?_⟩
  · rw [l] at k ⊢
    exact k.pass a
  have diff : written z n d s≠written x n d s := fun eq =>
    r.1 (j.symm.trans (k.output.mp eq))
  rw [v.toggle]
  exact (show ∀ i j k : Bool, j≠k → (!i)=(i ^^ (j ^^ k)) by decide) _ _ _ diff

end Rule30.Rotor.Front.Pair.Compass.Probe
