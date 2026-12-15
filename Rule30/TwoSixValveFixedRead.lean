import Rule30.TwoSixValveFixedInput

/-!
The reader makes a fixed change of coordinates. Every payload
and marker bit comes from the present row. The first terminating
pair recovers the field width even in the middle of a lap.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Ruler (frame)
open Packet (Has evolve)
open Plan.Packed (join)

def project (u : Row) : Row := fun j =>
  if j<0 then
    let d := (-1-j).toNat
    u (address (d/17-1)+↑(16-d%17:Nat))
  else u j

theorem project_loc (u : Row) (i : Nat) (k : Int) (l : 0≤k ∧ k<17) :
    project u (loc i+k)=u (address i+k) := by
  rw [project,if_pos (by unfold loc page;omega)]
  dsimp only
  rw [show (-1-(loc i+k)).toNat/17-1=i by unfold loc page;omega,
    show ↑(16-(-1-(loc i+k)).toNat%17:Nat)=k by unfold loc page;omega]

private theorem extra (t : Nat) (p : Checkpoint t) (x y : Bool) :
    Pattern (evolve (join 1 17 (block x y) term) t) x y ∧
    let r := evolve (join 1 17 term 0) t
    r.testBit 1≠r.testBit 2 := by
  rcases p with rfl|rfl|rfl|rfl <;> decide +revert +kernel

variable {x y w t i : Nat} {u : Row}

theorem Ready.slice (h : Ready u x y w) (p : Checkpoint t) (i : Nat) :
    Has (frame u t) (address i) 6
      (evolve (join 1 17 (word x y w i) (word x y w (i+1))) t) := by
  have e : Has u (address i+↑(17:Nat)) 17 (word x y w (i+1)) := by
    rw [show address i+↑(17:Nat)=address (i+1) by unfold address;omega]
    exact h.store _
  have r := ((h.store i).append e).after (m:=6) t (by unfold Checkpoint at p;omega)
  intro j l
  rw [r j l,frame]
  congr 1;omega

theorem Ready.data (h : Ready u x y w) (p : Checkpoint t) (l : i<w) :
    frame u t (address i)=(x-1).testBit i ∧
    frame u t (address i+5)=(y-1).testBit i ∧
    frame u t (address i+1)=frame u t (address i+2) := by
  by_cases q : i+1<w
  · have f := h.store i
    have g := h.store (i+1)
    rw [word,if_pos l] at f
    rw [word,if_pos q,show address (i+1)=address i+17 by unfold address;omega] at g
    exact held f g p
  have r := h.slice p i
  rw [word,if_pos l,word,if_neg q,if_pos (by omega),field] at r
  obtain ⟨f,g,e⟩ := (extra t p ((x-1).testBit i) ((y-1).testBit i)).1
  rw [r _ (by decide),r _ (by decide)] at e
  rw [r _ (by decide)] at f g
  simpa using And.intro f (And.intro g e)

theorem Ready.visible (h : Ready u x y w) (p : Checkpoint t) :
    Tape (project (frame u t)) (x-1) (y-1) w := by
  have f := h.bound
  refine ⟨by omega,?_,?_⟩
  · intro i l
    have r := h.data p l
    have e : project (frame u t) (loc i)=frame u t (address i) := project_loc _ _ 0 (by decide)
    rw [e,project_loc _ _ 5 (by decide),project_loc _ _ 1 (by decide),project_loc _ _ 2 (by decide)]
    exact r
  have r := h.slice p w
  rw [word,if_neg (by omega),if_pos rfl,word,if_neg (by omega),if_neg (by omega)] at r
  have e := (extra t p false false).2
  dsimp only at e
  rw [r _ (by decide),r _ (by decide)] at e
  rw [project_loc _ _ 1 (by decide),project_loc _ _ 2 (by decide)]
  exact e

theorem Ready.same (h : Ready u x y w) (p : Checkpoint t) {j : Nat} (l : j≤11) :
    project (frame u t) j=frame (row x y) t j := by
  rw [project,if_neg (by omega)]
  have e := h.head.after (m:=12) t (by unfold Checkpoint at p;omega) j (by omega)
  have f := (Native.Suffix.after (Rotor.ready x y).head t) j
  rw [e] at f
  simpa only [frame,Int.zero_add,Int.add_zero,Int.natCast_zero,Int.add_comm] using f

theorem Ready.shows (h : Ready u x y w) (p : Checkpoint t) (g : t=8 → Live x y) :
    Shows (project (frame u t)) t (shown t x y) := by
  obtain ⟨a,b,c,d,z,e,f⟩ := (Rotor.ready x y).shows p g
  obtain ⟨_,rfl,rfl⟩ := z.unique ((Rotor.ready x y).visible p)
  refine ⟨?_,_,_,_,h.visible p,?_,?_⟩
  · intro j
    rw [h.same p (by rcases p with rfl|rfl|rfl|rfl <;> simp only [pc] <;>
      repeat' first | omega | split),a]
  · rw [h.same p (by unfold lowX;split <;> omega)];exact e
  rw [h.same p (by unfold lowY;repeat' first | omega | split)];exact f

end Rule30.Two.Six.Valve.Rotor.Fixed
