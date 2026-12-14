import Rule30.CompassRadixFixed

/-!
Use width two initially and the empty Chime payload throughout.
All programs and both numerical inputs use the same periodic tails,
board, and moving event detector. The full-row decoder recovers
the count and every program setting, independently of that event.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (state)
open Ruler (frame)

abbrev board : Panel := Chime.device []
def input (p : Program) (c : Nat) := Chime.input (state (rank 2 p c)) []
def row (p : Program) (c : Nat) := Chime.code.row (input p c)
def clock (x : Row) := board.returns 2 x
def extract (radius : Nat) (y : Row) := (Chime.decode 0 radius y).1.rank

theorem prepared (p : Program) (c : Nat) : row p c=board.row (rank 2 p c) := by
  rw [row,input,Chime.prepare,Gray.rankAt]

theorem radius (p : Program) (c r : Nat) :
    Chime.radius (rank 2 p (c+r)) []=
    Chime.radius (rank 2 p c) []+2*board.elapsed 2 p c r := by
  have a := (board.reaches (w:=2) (by decide) p c r).2.1
  have b := Nat.mul_le_mul_left board.P a
  rw [Chime.radius,Chime.radius,Chime.tick,Chime.tick,Panel.elapsed,Panel.span,Nat.mul_sub]
  unfold board at b ⊢
  omega

theorem loop (p : Program) (c r : Nat) :
    let x := row p c
    let n := rank 2 p (c+r)
    let v := rank 2 p (c+r+1)
    let t := board.elapsed 2 p c r
    let y := frame x t
    let b := extract (Chime.radius (rank 2 p c) []+2*t) y
    r≤t ∧ (∀ d, clock x r d ↔ d=t) ∧ y=board.row n ∧ b=n ∧
      value 2 b=c+r ∧ (∀ i, program 2 b i=setting 2 p i) ∧
      (∀ d, board.event 2 y d=decide (d=board.span n v)) ∧
      frame y (board.span n v)=board.row v := by
  obtain ⟨a,_,u⟩ := board.reaches (w:=2) (by decide) p c r
  have g := step (w:=2) (by decide) p (c+r)
  dsimp only
  rw [prepared,u,←radius,extract]
  have e : Chime.decode 0 (Chime.radius (rank 2 p (c+r)) []) (board.row (rank 2 p (c+r)))=
      (state (rank 2 p (c+r)),[]) := Chime.read _ [] (Nat.le_refl _)
  rw [e,Gray.rankAt]
  exact ⟨a,board.exactReturns (by decide) p c r,rfl,rfl,recover (by decide) _ _,
    retained (by decide) _ _,board.alarm g,board.done g⟩

theorem disjoint {p q : Program} {i : Nat} (e : setting 2 p i≠setting 2 q i)
    (c d r s : Nat) :
    frame (row p c) (board.elapsed 2 p c r) ≠ frame (row q d) (board.elapsed 2 q d s) := by
  rw [(loop p c r).2.2.1,(loop q d s).2.2.1]
  intro h
  let b := Chime.radius (rank 2 p (c+r)) []+Chime.radius (rank 2 q (d+s)) []
  have x : extract b (board.row (rank 2 p (c+r)))=rank 2 p (c+r) := by
    have z := Chime.read (rank 2 p (c+r)) [] (r:=b) (by unfold b;omega)
    unfold extract board
    rw [show 0=([ ] : Pulse.Word).length from rfl,z,Gray.rankAt]
  have y : extract b (board.row (rank 2 q (d+s)))=rank 2 q (d+s) := by
    have z := Chime.read (rank 2 q (d+s)) [] (r:=b) (by unfold b;omega)
    unfold extract board
    rw [show 0=([ ] : Pulse.Word).length from rfl,z,Gray.rankAt]
  exact separate (by decide) e _ _ (x.symm.trans ((congrArg (extract b) h).trans y))

theorem install (b : Nat) (p : Program) {u : Gray.Words} (g : u.y≤b) :
    let d := load b p
    let c := init b u
    let x := row d c
    let stateAt := fun i => frame x (board.elapsed 2 d c i)
    let get := fun i => registers 2 (b+1)
      (extract (Chime.radius (rank 2 d c) []+2*board.elapsed 2 d c i) (stateAt i))
    get 0=u ∧ (∀ i≤u.y, get i=⟨u.x,u.y-i⟩) ∧
      ∀ r, ∀ s≤b,
        let i := u.y+1+((b+1)*r+s)
        get i=⟨u.x+1+r,b-s⟩ ∧ get (i+1)=
          if s=b then ⟨u.x+1+r+1,b⟩ else ⟨u.x+1+r,b-s-1⟩ := by
  have f (i : Nat) := (loop (load b p) (init b u) i).2.2.2.1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [f,(countdown board (w:=2) (by decide) b p g (Nat.zero_le _)).1];simp
  · intro i v
    rw [f];exact (countdown board (by decide) b p g v).1
  intro r s z
  rw [f,f,←Nat.add_assoc (init b u) _ 1]
  have h := cycle board (w:=2) (by decide) b p g r z
  exact ⟨h.1,h.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Radix
