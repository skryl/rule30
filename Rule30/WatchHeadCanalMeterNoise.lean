import Rule30.WatchHeadCanalMeterResult

/-! The live circuit can be embedded in a larger system that overwrites
any cell outside the protected part of the next row on every single tick.
The region required for a write retreats as the bit travels west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

def Clean (y : Nat → Row) (t : Nat) (r : Int) :=
  ∀ j : Int, j≤r → y (t+1) j=Rule30.step (y t) j

def Follows (y : Nat → Row) (s d : Nat) :=
  ∀ i<duration d, Clean y (s+i) (-41+↑(stage d (i+1)).width)

variable {y : Nat → Row} {s d t j : Nat} {x z : Row} {b : Bool}

theorem Lower.copy (h : Lower x 0 t) (p : ∀ i : Int,i≤0 → z i=x i) :
    Lower z 0 t := by
  intro i
  rw [p _ (by omega),h]

theorem holdLock (h : Locked x 0 t) (p : ∀ i : Int,i≤11 → z i=x i) :
    Locked z 0 t := by
  obtain ⟨u,w,v,m⟩ := h
  refine ⟨Lower.copy u (fun i l => p i (by omega)),w,v,fun i l => ?_⟩
  rw [p _ (by omega)]
  exact m i l

theorem Follows.flow (p : Follows y s d) (a : At (y s) d 0)
    (v : d<4) (l : t≤duration d) : At (y (s+t)) d t := by
  induction t with
  | zero => exact a
  | succ i ih =>
    have h := ih (by omega)
    obtain ⟨w,r,c,g⟩ := (Stage.advance h.1 h.2 (shiftCheck ⟨d,v⟩ ⟨i,l⟩)).2
    refine ⟨?_,r,c,?_⟩
    · intro k
      rw [←Nat.add_assoc,p i l _ (by omega),w,Nat.add_assoc]
    intro k q
    rw [←Nat.add_assoc,p i l _ (by omega)]
    exact g k q


/-- The quiet branch can ignore everything strictly east of x11. -/
theorem lockedForever (q : Locked (y s) 0 t)
    (p : ∀ k, Clean y (s+k) 11) (k : Nat) : Locked (y (s+k)) 0 (t+k) := by
  induction k with
  | zero => exact q
  | succ k ih => exact holdLock ih.step.2 (p k)

/-- For a low operand, the required eastern edge of the next
row never exceeds 6 during the write and −2 during the read. -/
theorem writeEdge (i : Fin 19) :
    -41+(↑(stage (writeTag false) (i.val+1)).width : Int)≤6 := by
  decide +revert +kernel

theorem readEdge (i : Fin 54) :
    -41+(↑(stage (readTag false) (i.val+1)).width : Int)≤ -2 := by
  decide +revert +kernel

theorem Follows.stored (p : Follows y s (writeTag false))
    (a : Low (y s)) : Stored (y (s+19)) false :=
  (p.flow a.begin (by decide) (by decide)).written

theorem Follows.after (p : Follows y s (readTag false))
    (a : Stored (y s) false) :
    Single (y (s+7)) false ∧ tape (y (s+26))=[] ∧
    (∀i<54,y (s+i) (-26)=beat (19+i)) ∧ y (s+54) (-26)=false := by
  have go (i : Nat) (l : i≤54) := p.flow a.begin (by decide) (t:=i) l
  refine ⟨(go _ (by decide)).read,(go _ (by decide)).empty,?_,?_⟩
  · intro i l
    have q := (go i (by omega)).clock (by decide) (by change i≤54;omega)
    rw [if_neg (fun g => (Nat.ne_of_lt l) g.2)] at q
    exact q
  exact ((go 54 (by decide)).clock (by decide) (by decide)).trans (by decide)


/-- A low operand on *any* lap survives fresh outside edits every
tick, through the actual data transfer and first missing pulse. -/
theorem noisyRelease (g : Waiting y j) (a : Low (y (26*j)))
    (p : Follows y (26*j) (writeTag false))
    (q : Follows y (26*j+19) (readTag false)) : Released y j := by
  have z := p.stored a
  obtain ⟨h,e,r,u⟩ := q.after z
  refine ⟨g,⟨single a.1,a.bit,z.pair,h,e⟩,finishBreak ?_ r u⟩
  intro i l
  by_cases v : i<26*j
  · exact g.2 i v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  have w := (p.flow a.begin (by decide) (t:=k) (by change k≤19;omega)).clock
    (by decide) (by change k≤19;omega)
  rw [if_neg (fun r => (by decide : writeTag false≠2) r.1)] at w
  rw [period]
  simpa only [show onset (writeTag false)=0 by decide,Nat.zero_add] using w

theorem noisyEdges (g : Waiting y j) (a : Low (y (26*j)))
    (p : ∀i<19, Clean y (26*j+i) 6)
    (q : ∀i<54, Clean y (26*j+19+i) (-2)) : Released y j :=
  noisyRelease g a (fun i l k h => p i l k (Int.le_trans h (writeEdge ⟨i,l⟩)))
    (fun i l k h => q i l k (Int.le_trans h (readEdge ⟨i,l⟩)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
