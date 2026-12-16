import Rule30.PentaPostCapacity
import Rule30.PentaPostMeasure

/-! Exact period-break obstructions on genuine compiled controls,
without any condition on the detector's eastern background. -/
namespace Rule30.Penta.Post.Rhythm
set_option Elab.async false

def Arrival (f : Nat → Row) (bg : Row) :=
  ∀y,Rightmost (f y) bg (-↑(width y))

def overlay (bg : Row) (y : Nat) : Row := fun i => row y i ^^ bg i

variable {f : Nat → Row} {bg : Row} {a b : Nat}

theorem ordinary : Arrival row (fun _ => false) := by
  intro y
  constructor
  · have g : row y (-↑(width y))=true := front Pulse.source (tape y)
    rw [g];exact (by decide : true≠false)
  exact tail Pulse.source (tape y)

theorem shared (bg : Row) : Arrival (overlay bg) bg := by
  intro y
  obtain ⟨z,h⟩ := ordinary y
  constructor
  · rw [overlay]
    exact (by decide : ∀a b : Bool,a≠false → (a ^^ b)≠b) _ _ z
  intro i l
  rw [overlay,h i l,Bool.false_xor]

theorem meeting (h : Arrival f bg) (e : width a<width b) :
    Rightmost (f a) (f b) (-↑(width a)) := by
  constructor
  · rw [(h b).2 _ (by omega)]
    exact (h a).1
  intro i l
  exact ((h a).2 i l).trans ((h b).2 i (by omega)).symm

def distance (i : Int) (y : Nat) := (i+↑(width y)).toNat

theorem disruption (h : Arrival f bg) (i : Int) (T K : Nat) :
    ∃y, (¬Two.CM.Terminates Two.CM.example3 (control y)) ∧
      ∀p,0<p → p≤K → Break (f y) i T p (distance i y) := by
  let a := T+2*K+i.natAbs
  let b := width a
  have g : width a<width b := large b
  have y := large a
  have l : T+2*K≤distance i a := by unfold distance;unfold a at *;omega
  have u : distance i a≤distance i b := by unfold distance;omega
  have r : Rightmost (f a) (f b) (i-↑(distance i a)) := by
    rw [show i-↑(distance i a)= -↑(width a) by unfold distance;unfold a at *;omega]
    exact meeting h g
  by_cases z : ∀p,0<p → p≤K → Break (f a) i T p (distance i a)
  · exact ⟨a,live a,z⟩
  refine ⟨b,live b,?_⟩
  intro q k w
  apply Classical.byContradiction
  intro no
  apply z
  intro p j v
  rcases pair (T:=T) r j k (by omega) with t|⟨d,s,o,t⟩
  · exact t
  exact False.elim (no ⟨d,s,by omega,t⟩)

theorem compiled (i : Int) (T K : Nat) :
    ∃y, (∀t,alarm (trace (row y)) t=false) ∧
      ∀p,0<p → p≤K → Break (row y) i T p (distance i y) := by
  obtain ⟨y,_,h⟩ := disruption ordinary i T K
  exact ⟨y,no_mark y,h⟩

theorem no_detector (i : Int) (T p : Nat) (l : 0<p) :
    ¬∀s,(∃d≥T,run (Post.row Two.CM.example3 s) (d+p) i≠
        run (Post.row Two.CM.example3 s) d i) ↔
      Two.CM.Terminates Two.CM.example3 s := by
  intro h
  obtain ⟨y,z,g⟩ := disruption ordinary i T p
  obtain ⟨d,f,_,r⟩ := g p l (Nat.le_refl _)
  exact z ((h (control y)).mp ⟨d,f,r⟩)

end Rule30.Penta.Post.Rhythm
