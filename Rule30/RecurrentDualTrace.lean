import Rule30.RecurrentDualBoard

/-!
At any addressed first write a diagnosis changes just that cell.
On the simultaneous tape its matching second write is the only one
that changes. During the original calculation a low edit at either
write also toggles every later selector, while a high edit of the
first result leaves every later selector alone.
-/
namespace Rule30.Recurrent.Dual
open Line

theorem different (i j : Nat) (v w : Bool) :
    ray i v = ray j w ↔ i=j ∧ v=w := by
  constructor
  · intro eq
    have d : i=j := by
      rcases Nat.lt_trichotomy i j with lt|h|gt
      · have := wide lt v w;omega
      · exact h
      · have := wide gt w v;omega
    subst j
    refine ⟨rfl,?_⟩
    cases v <;> cases w <;> simp [ray] at *
  · rintro ⟨rfl,rfl⟩;rfl

theorem nearby (i j : Nat) (v w : Bool) (k : Int) (lo : 1 ≤ k) (hi : k ≤ 2) :
    ray i v + k ≠ ray j w := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := wide lt v w;omega
  · subst j;unfold ray;split <;> split <;> omega
  · have := wide gt w v;omega

theorem single (x : Row) (i j : Nat) (v w : Bool) :
    Ruler.frame (toggle x (ray i v)) 1 (ray j w) =
      (Ruler.frame x 1 (ray j w) ^^ decide (j=i ∧ w=v)) := by
  rw [next_site,next_site,toggle,toggle,toggle,if_neg (nearby j i w v 1 (by decide) (by decide)),
    if_neg (nearby j i w v 2 (by decide) (by decide))]
  by_cases eq : j=i ∧ w=v
  · rw [if_pos ((different _ _ _ _).2 eq),decide_eq_true eq]
    simp
  · rw [if_neg (mt (different _ _ _ _).1 eq),decide_eq_false eq,Bool.xor_false]

theorem hit (ps : List Command) (a b : Bool) (n i j : Nat) (v w : Bool)
    {p : Command} (le : j ≤ n) (eq : ps[j]? = some p) :
    let y := Ruler.frame (panel ps a b n) 58
    let z := write2 p (control a b ps j)
    Ruler.frame (toggle y (ray i v)) 1 (ray j w) =
      ((if w then z.2 else z.1) ^^ decide (j=i ∧ w=v)) := by
  dsimp only
  rw [single,← Ruler.add]
  have h := (second_visit ps a b n j le eq).2
  cases w
  · have u := congrArg Prod.fst h
    simp only [front] at u
    rw [show (58:Nat)+1=59 by decide,u];rfl
  · have u := congrArg Prod.snd h
    simp only [front] at u
    rw [show (58:Nat)+1=59 by decide,u];rfl

/-- The first comparison row is at the next command. Later rows
advance only by ordinary Rule 30. -/
def aftermath (x : Row) (d : Delays) (i : Nat) (e u v : Bool) : Nat → Row
  | 0 => frame (sends x e u v) (8*d i)
  | k+1 => frame (aftermath x d i e u v k) (elapsed d (i+k+1))

theorem effect (p : Command) (g e u v : Bool) :
    transmit p g e u v = (act (some p) g ^^ (e ^^ u)) := by
  obtain ⟨a,b,c⟩ := p
  decide +revert +kernel

variable {p : Command} (d : Delays) (ps : List Command) (a b : Bool) (i : Nat)

theorem feedback (eq : ps[i]? = some p) (e u v : Bool) (k : Nat) :
    Active d ps (i+k+1) (aftermath (visit d ps a b i) d i e u v k)
      (control a b ps (i+k+1) ^^ (e ^^ u)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,control,eq,aftermath,← effect]
    exact Line.skip (((active _ _ _ _ _).setup eq).direct e u v)
  | succ k ih =>
    have z := ih.next
    rw [cast] at z
    exact z

theorem suffix (eq : ps[i]? = some p) (e u v : Bool) (k : Nat) :
    let z := aftermath (visit d ps a b i) d i e u v k
    let x := visit d ps a b (i+k+1)
    Routing.Op.LeftEq z x ∧ gate z 0 = (gate x 0 ^^ (e ^^ u)) := by
  have h := feedback d ps a b i eq e u v k
  have r := active d ps a b (i+k+1)
  dsimp only
  rw [r.output.2]
  exact ⟨h.base.trans r.base.symm,h.output.2⟩

theorem destinations (eq : ps[i]? = some p) (e u v : Bool) (k : Nat)
    {q : Command} (late : ps[i+k+1]? = some q) :
    let z := aftermath (visit d ps a b i) d i e u v k
    let g := control a b ps (i+k+1) ^^ (e ^^ u)
    (z (-9),z (-5),z (-3)) = q ∧
    (run z 58 49,run z 58 53) = write1 q g ∧
    (run z 59 50,run z 59 54) = write2 q g := by
  have r := (feedback d ps a b i eq e u v k).setup late
  have s := r.firstWrite false
  rw [unmarked,Bool.xor_false] at s
  simp only [read,Prod.mk.injEq] at s
  have t := r.secondWrite false false false false
  simp only [after_step,Bool.xor_false] at t
  dsimp only
  rw [r.fields.1,r.fields.2.1,r.fields.2.2,select,s.1.1,s.2.1,t]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Recurrent.Dual
