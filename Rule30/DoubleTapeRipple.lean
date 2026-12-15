import Rule30.DoubleTapeRippleTable

/-! From the actual zero flag to signed arithmetic on a six-bit
register. The last three data bits close at increasing delays. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple
open Ruler

def value (a b c d e f : Bool) := raw a b c+8*d.toNat+16*e.toNat+32*f.toNat

def initialValue (x : Row) :=
  read x+8*(x 168).toNat+16*(x 148).toNat+32*(x 128).toNat

def result (x : Row) :=
  read (frame x 11)+8*(frame x 19 168).toNat+16*(frame x 30 148).toNat+
    32*(frame x 42 128).toNat

def changeBy (p hit : Bool) := if hit then (if p then 1 else 63) else 0

def Ready (x : Row) (n : Nat) (p a b c d e f : Bool) :=
  State x n p a b c ∧ Fits x 128 52 (extra p d e f)

variable {x : Row} {n : Nat} {p a b c d e f : Bool}

theorem Ready.packed (h : Ready x n p a b c d e f) :
    (control p a b c d e f (decide (n=0))).Has x 128 := by
  have high : Fits x 180 24 (field p a b c (decide (n=0))) := by
    have eq (p a b c r : Bool) :
        field p a b c r=(code p a b c ||| ((9+4*(!r).toNat) <<< 20)) ∧
        code p a b c<2^20 := by decide +revert +kernel
    obtain ⟨u,v,w,z⟩ := h.1.1.bits
    rw [show decide (512*n=0)=decide (n=0) by exact decide_eq_decide.mpr (by omega)] at w
    have top : Fits x 200 4 (9+4*(!decide (n=0)).toNat) := by
      have key (q : Bool) :
          let b := 9+4*(!q).toNat
          b.testBit 0=true ∧ b.testBit 1=false ∧ b.testBit 2=(!q) ∧ b.testBit 3=true := by
        decide +revert +kernel
      obtain ⟨k,l,m,r⟩ := key (decide (n=0))
      intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
      · exact u.trans k.symm
      · exact v.trans l.symm
      · exact w.trans m.symm
      exact z.trans r.symm
    rw [(eq _ _ _ _ _).1]
    exact h.1.2.join top (eq _ _ _ _ false).2
  exact h.2.join high (opening _ _ _ _).1

theorem Ready.open (h : Ready x n p a b c d e f) :
    initialValue x=value a b c d e f := by
  obtain ⟨_,u,v,w⟩ := opening p d e f
  have k : x 168=d := (h.2 40 (by decide)).trans u
  have l : x 148=e := (h.2 20 (by decide)).trans v
  have m : x 128=f := (h.2 0 (by decide)).trans w
  rw [initialValue,value,k,l,m,initial h.1.2]

set_option maxHeartbeats 2000000 in
theorem Ready.writes (h : Ready x n p a b c d e f) :
    let pulse := enable p a b c (decide (n=0))
    frame x 19 168=(d ^^ pulse) ∧
    frame x 30 148=(e ^^ (pulse && (d == p))) ∧
    frame x 42 128=(f ^^ (pulse && (d == p) && (e == p))) := by
  obtain ⟨u,v,w⟩ := table p a b c d e f (decide (n=0))
  have a1 := (h.packed.run 19).showBit u
  have a2 := (h.packed.run 30).showBit v
  have a3 := (h.packed.run 42).showBit w
  exact ⟨a1,a2,a3⟩

private theorem arithmetic (p a b c d e f hit : Bool) :
    let pulse := enable p a b c hit
    (raw a b c+delta p hit)%8+8*(d ^^ pulse).toNat+
      16*(e ^^ (pulse && (d == p))).toNat+
      32*(f ^^ (pulse && (d == p) && (e == p))).toNat=
      (value a b c d e f+changeBy p hit)%64 := by
  decide +revert +kernel

theorem Ready.command (h : Ready x n p a b c d e f) :
    initialValue x=value a b c d e f ∧ frame x 1 200=decide (n=0) ∧
    result x=(initialValue x+changeBy p (frame x 1 200))%64 := by
  obtain ⟨u,v,w⟩ := h.1.command
  obtain ⟨k,l,m⟩ := h.writes
  refine ⟨h.open,v,?_⟩
  rw [result,k,l,m,w,u,v,h.open]
  exact arithmetic _ _ _ _ _ _ _ _

/-- Force one physical output while leaving the rest of that row intact. -/
def setRay (x : Row) (j : Int) (r : Bool) : Row := fun i => if i=j then r else x i

theorem force {y : Row} {j k : Int} {t : Nat} {p d hit : Bool}
    (source : y j=(p ^^ hit)) (natural : frame y t k=(d ^^ hit))
    (flipped : frame (toggleCell y j) t k=(d ^^ !hit)) (r : Bool) :
    frame (setRay y j r) t k=(d ^^ (r ^^ p)) := by
  by_cases same : r=y j
  · have eq : setRay y j r=y := by funext i;simp [setRay,same];intro e;rw [e]
    rw [eq,natural,same,source]
    cases hit <;> cases p <;> rfl
  have eq : setRay y j r=toggleCell y j := by
    funext i
    by_cases e : i=j
    · subst i
      rw [setRay,toggleCell,if_pos rfl,decide_eq_true rfl]
      exact (show ∀ r b : Bool, r≠b → r=(b ^^ true) by decide) _ _ same
    simp [setRay,toggleCell,e]
  rw [eq,flipped]
  rw [source] at same
  exact (show ∀ r p h d : Bool, r≠(p ^^ h) → (d ^^ !h)=(d ^^ (r ^^ p)) by decide)
    _ _ _ _ same

theorem Ready.link34 (h : Ready x n p p p p d e f) (r : Bool) :
    frame (setRay (frame x 11) 180 r) 8 168=(d ^^ (r ^^ p)) := by
  obtain ⟨u,v⟩ := fourth p d e f (decide (n=0))
  refine force (hit:=decide (n=0)) ((h.packed.run 11).showBit u) ?_
    (((h.packed.run 11).toggle 52).run 8 |>.showBit v) r
  rw [←add]
  simpa [enable] using h.writes.1

theorem Ready.link45 (h : Ready x n p p p p p e f) (r : Bool) :
    frame (setRay (frame x 19) 168 r) 11 148=(e ^^ (r ^^ p)) := by
  have u := fifth p e f (decide (n=0))
  refine force (hit:=decide (n=0)) ?_ ?_
    (((h.packed.run 19).toggle 40).run 11 |>.showBit u) r
  · simpa [enable] using h.writes.1
  rw [←add]
  simpa [enable] using h.writes.2.1

theorem Ready.link56 (h : Ready x n p p p p p p f) (r : Bool) :
    frame (setRay (frame x 30) 148 r) 12 128=(f ^^ (r ^^ p)) := by
  have u := sixth p f (decide (n=0))
  refine force (hit:=decide (n=0)) ?_ ?_
    (((h.packed.run 30).toggle 20).run 12 |>.showBit u) r
  · simpa [enable] using h.writes.2.1
  rw [←add]
  simpa [enable] using h.writes.2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple
