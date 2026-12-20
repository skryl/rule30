import Rule30.TrackSpoolQuotientFieldForkBoard

/-!
All programs and fresh operands have the same two exteriors. Even the
size bound for the finite nonperiodic region depends only on lengths.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave
open HiddenTile.Restart (Past)

variable {D : Nat} {k j : Int} {w : Row}

theorem finite_gate (g : Table) (b : Bool) (h : Past w k) (l : k≤j-drift) :
    Past (gate j g b w) (k-4*↑period) := by
  unfold drift at l
  have a := placePart_finite (a:=.ab) (j:=j-147195-1224-3672) h (by
    simp only [Part.port,Part.cost];omega)
  rw [show Part.ab.cost=897 by rfl] at a
  have r := tape_finite code (j:=j-147195-1224) a (by rw [show code.length=3 by rfl];omega)
  rw [show code.length=3 by rfl] at r
  have s := block_finite .s34 (j:=j-147195) r (by omega)
  have f := tape_finite (compile (choose g)) (j:=j-315) s (by rw [LampStop.Octave.size];omega)
  rw [LampStop.Octave.size] at f
  have p := f.underneath (j:=Part.ba.port j) (by simp only [Part.port,Part.cost];omega)
      (Grid.Revisit.PhaseCounter.Dock.tone 43) 879
  intro i y
  unfold period at y
  rw [gate,supply,load,if_pos (by omega)]
  exact p i (by omega)

theorem finite_line (u : Program) (h : Past w k) (l : k≤site j u.length) :
    Past (line j u w) (k-4*↑(ticks u.length)) := by
  induction u generalizing j with
  | nil => simpa [line,ticks] using h
  | cons c v ih =>
    obtain ⟨g,b⟩ := c
    rw [List.length_cons,show site j (v.length+1)=site (j-drift) v.length by
      unfold site drift;omega] at l
    have f := finite_gate g b (j:=j) (ih l) (by unfold site drift ticks period at *;omega)
    rw [line,List.length_cons,show k-4*↑(ticks (v.length+1))=k-4*↑(ticks v.length)-4*↑period by
      unfold ticks period;omega]
    exact f

def bound (n m : Nat) :=
  LampStop.Octave.limit (delay n m) 2-4*↑(879+ticks m+age n:Nat)

theorem tight (D : Nat) : LampStop.Octave.limit D 2≤origin D 2 := by
  unfold LampStop.Octave.limit origin Grid.Revisit.PhaseCounter.Wheel.limit
    Grid.Revisit.PhaseCounter.Wheel.origin HiddenTile.Restart.base
    Grid.Revisit.PhaseCounter.Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center
  omega

theorem finite_base (v : List Op) (p : Program) :
    Past (base v p) (bound v.length p.length) := by
  let D := delay v.length p.length
  let j := port D p.length
  have l := tight D
  have c := placePart_finite (a:=.ba) (j:=terminal D) (exterior D [.s23,.s12]) (by
    rw [show ([Op.s23,.s12]).length=2 by rfl];simp only [Part.port,Part.cost,terminal];omega)
  rw [show Part.ba.cost=879 by rfl,show ([Op.s23,.s12]).length=2 by rfl] at c
  have d := finite_line p (j:=j) c (by unfold j site port terminal;omega)
  have e := placePart_finite (a:=.ab) (j:=j+297) d (by
    simp only [Part.port,Part.cost,j,port,terminal,drift];omega)
  rw [show Part.ab.cost=897 by rfl] at e
  have f := tape_finite (pre v) (j:=head v.length p.length) e (by
    rw [size_pre];unfold head port terminal drift;unfold D at l ⊢;omega)
  rw [size_pre,show LampStop.Octave.limit D 2-4*↑(879:Nat)-4*↑(ticks p.length)-4*↑(897:Nat)-
    4*↑(3552*(v.length+120):Nat)=bound v.length p.length by
    unfold bound age D;omega] at f
  exact f

theorem outside (i : Fin 8) (v : List Op) (p : Program) :
    Past (board i v p) (bound v.length p.length) ∧
    ∀r,head v.length p.length+305≤r → board i v p r=false := by
  refine ⟨?_,silent _ _ _⟩
  intro r l
  have a := tight (delay v.length p.length)
  have u : r<head v.length p.length := by
    unfold bound at l
    unfold head port terminal drift
    omega
  rw [board,launch,if_pos u]
  exact finite_base v p r l

end Rule30.TrackSpool.Quotient.Field.Fork
