import Rule30.ForwardRoutesRun

/-!
Separate comparison copies only. At a finish the entire suffix
beginning at B may be replaced freely. The next load retains the
replacement and the same law applies indefinitely. Changing just B
reverses every future high destination. Changing just C at the
selective write reverses the following parity output.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardWall (Through flipSite earlier)

def Board.endAt (b : Board) (z : Tape) := b.finish (b.input z).a

def Board.store (b : Board) (z : Tape) := steps z (b.endAt z)

def Board.resume (b : Board) (z w : Tape) := steps w (b.period-b.endAt z)

def Board.enter (b : Board) (z : Tape) (k : Nat) := b.input (b.visit z k)

variable {b : Board} {z w : Tape} {t : Nat}

theorem rewind (a : Through z b.base b.d) (e : Through w (steps z t) (b.d+1)) :
    Through (passes w t) b.base b.d ∧ (b.input (passes w t)).a = (b.input z).a := by
  have r : Through (passes w t) z (b.d+1) := by
    apply backward (t:=t)
    rw [cancel]
    exact e
  exact ⟨fun i u => (r _ (by omega)).trans (a i u),r.time b.load (b.d+1) (by omega)⟩

theorem Active.reenter (h : Active b) (a : Through z b.base b.d)
    (e : Through w (b.store z) (b.d+1)) :
    Through (b.resume z w) b.base b.d ∧
    b.input (b.resume z w) = cells w b.d ∧
    ∀ k, b.enter (b.resume z w) k = b.advance (cells w b.d) k := by
  obtain ⟨r,s⟩ := rewind (t:=b.endAt z) a e
  have t : b.endAt z < b.period := (h.ended a).1
  have u : steps (passes w (b.endAt z)) b.period = b.resume z w := by
    rw [show b.period=b.endAt z+(b.period-b.endAt z) by omega,steps_add,cancel]
    rfl
  have v := (h.ended r).2
  rw [s,u,Board.frame,show b.finish (b.input z).a=b.endAt z from rfl,cancel] at v
  have l : Through (b.resume z w) b.base b.d := by rw [←u];exact h.circuit.refresh r
  refine ⟨l,v,?_⟩
  intro k
  rw [Board.enter,h.future l,v]

theorem Active.readAfter (h : Active b) (a : Through z b.base b.d)
    (e : Through w (steps z b.route) (b.d+1)) :
    cells (steps w (b.readC (b.input z).a-b.route)) b.d =
      b.scheme.merge (cells w b.d) := by
  obtain ⟨r,s⟩ := rewind a e
  obtain ⟨_,t,_,_,_,_,m,_⟩ := h.run r
  change b.route < b.readC (b.input (passes w b.route)).a at t
  change b.frame (passes w b.route) (b.readC (b.input (passes w b.route)).a) = _ at m
  rw [s] at t
  rw [s,Board.frame,Board.frame,cancel,
    show b.readC (b.input z).a = b.route + (b.readC (b.input z).a - b.route) by omega,
    steps_add,cancel] at m
  exact m

theorem Active.editC (h : Active b) (a : Through z b.base b.d) :
    let x := steps z b.route
    let y := flipSite x (b.d+3)
    let t := b.readC (b.input z).a-b.route
    let f := fun u => cells (steps u t) b.d
    (f y).d=(!(f x).d) ∧ (f y).c=(!(f x).c) ∧
    (f y).a=(f x).a ∧ (f y).b=(f x).b := by
  let x := steps z b.route
  let y := flipSite x (b.d+3)
  have e : Through y x (b.d+1) := earlier _ (by omega)
  dsimp only
  rw [h.readAfter a e,h.readAfter (w:=x) a (fun _ _ => rfl)]
  simp [Plan.merge,cells,flipSite,y,x,Bool.not_xor,Bool.xor_not]

theorem opposite (b : Board) {v u : Cells} (e : v.b=(!u.b)) (k : Nat) :
    (b.advance v k).b=(!(b.advance u k).b) := by
  induction k with
  | zero => exact e
  | succ k ih => exact congrArg (!·) ih

theorem Active.editB (h : Active b) (a : Through z b.base b.d) :
    let x := b.store z
    let y := flipSite x (b.d+2)
    let u := b.resume z x
    let v := b.resume z y
    b.input v = { b.input u with b := !(b.input u).b } ∧
    (b.frame v b.route).c=(!(b.frame u b.route).c) ∧
    (b.frame v b.route).d=(!(b.frame u b.route).d) ∧
    ∀ k, b.address (b.enter v k) = (!b.address (b.enter u k)) := by
  let x := b.store z
  let y := flipSite x (b.d+2)
  have e : Through y x (b.d+1) := earlier _ (by omega)
  obtain ⟨s,t,w⟩ := h.reenter a e
  obtain ⟨l,m,n⟩ := h.reenter (w:=x) a (fun _ _ => rfl)
  have q : cells y b.d = {cells x b.d with b := !(cells x b.d).b} := by
    simp [y,cells,flipSite]
  dsimp only
  rw [(h.early s).2.2,(h.early l).2.2,t,m,q]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Plan.select,Bool.not_xor,Bool.xor_not]
  · simp [Plan.select,Bool.not_xor,Bool.xor_not]
  intro k
  rw [w,n,Board.address,Board.address,opposite b (congrArg Cells.b q),Bool.not_xor]

end Rule30.ForwardRoutes
