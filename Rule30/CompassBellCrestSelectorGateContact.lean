import Rule30.CompassBellCrestSelectorGateProbe

namespace Rule30.HiddenTile.Difference.Gate
open Ruler (frame)
open Turn (Present)
open Pace (seam body Piece)

def Ready (x : Row) (a b : Bool) := West x ∧ Strip x (-64) 50 (pad a b)

def Signal (x : Row) (s : Bool) :=
  if s then Strip x (-14) 78 (body Piece.middle 0) else seam.On x (-14)

def answer (a b s : Bool) := if s then b else a

variable {x : Row} {a b s : Bool} {k n v : Nat}

theorem start (h : Ready x a b) (p : Strip x (-14) k v) :
    Present x (-64) 0 (50+k,2^50*v+pad a b) := by
  rw [Present,Ruler.origin]
  exact Pace.join (l:=50) h.2 p (small _ _)

theorem split_sound (h : Ready x a b) (p : Strip x (-14) k v) (l : split a b n k v=true) :
    Outcome x 0 a := by
  induction n generalizing k v with
  | zero => exact probe_sound h.1 (start h p) rfl l
  | succ n ih =>
    rw [split,Bool.or_eq_true,Bool.and_eq_true] at l
    rcases l with g|⟨g,r⟩
    · exact probe_sound h.1 (start h p) rfl g
    exact p.branch.elim (fun z => ih z g) (fun z => ih z r)

theorem decideAt (h : Ready x a b) (l : Signal x s) : Outcome x 0 (answer a b s) := by
  cases s with
  | false =>
    obtain ⟨i,hi,g⟩ := l
    exact split_sound h g (on_time a b ⟨i,hi⟩)
  | true => exact probe_sound h.1 (start h l) rfl (idle a b)

theorem read : ∀a b,(pad a b).testBit 41=a ∧ (pad a b).testBit 38=b :=
  by decide +kernel

theorem source (h : Ready x a b) (l : Signal x s) :
    x (-23)=a ∧ x (-26)=b ∧ x (-9)=s := by
  obtain ⟨f,g⟩ := read a b
  refine ⟨(h.2 41 (by decide)).trans f,(h.2 38 (by decide)).trans g,?_⟩
  cases s with
  | false =>
    obtain ⟨i,hi,z⟩ := l
    have r : ∀i : Fin seam.count,5<seam.width i.val ∧
        (seam.value i.val).testBit 5=false := by decide +kernel
    obtain ⟨t,e⟩ := r ⟨i,hi⟩
    exact (z 5 t).trans e
  | true => exact (l 5 (by decide)).trans (by decide +kernel)

end Rule30.HiddenTile.Difference.Gate
