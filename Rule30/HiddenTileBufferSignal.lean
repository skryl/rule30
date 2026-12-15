import Rule30.HiddenTileBufferCheck

/-! The reusable one-bit interface has an idle phase of zero or
seventeen ticks followed by one of the standard arriving prefixes. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece

def idlePair (t : Nat) := clock false t%4

def Signal (x : Row) (j : Int) (b : Bool) :=
  (∀ t, t<wait b → Strip (frame x t) j 2 (idlePair t)) ∧
  seam.On (frame x (wait b)) j

def Loaded (x : Row) (j : Int) (r : Bool) (a : Fin 3) :=
  Strip x (j-65) 65 (word r) ∧ (source a).On x j

variable {x : Row} {j : Int} {r : Bool} {a : Fin 3} {t : Nat}

theorem Loaded.first (p : Loaded x j r a) : (rows r a 0).On x (j-65) := by
  obtain ⟨q,i,hi,h⟩ := p
  obtain ⟨l,w,v⟩ := start r a ⟨i,hi⟩
  dsimp only at l w v
  refine ⟨i,l,?_⟩
  rw [w,v]
  exact join q h (by cases r <;> decide)

theorem Loaded.history (p : Loaded x j r a) (h : t≤finish r a) :
    (rows r a t).On (frame x t) (j-65) := by
  induction t with
  | zero => rw [Ruler.origin];exact p.first
  | succ t ih =>
    obtain ⟨i,hi,q⟩ := ih (by omega)
    have z := List.all_eq_true.mp (checked r a ⟨t,h⟩) i (List.mem_range.mpr hi)
    rw [Book.test,Bool.and_eq_true] at z
    exact Book.sound z.2 q

theorem Loaded.pair (p : Loaded x j r a) (h : t<finish r a) :
    Strip (frame x t) (j-65) 2 (tone r t) := by
  obtain ⟨i,hi,q⟩ := p.history (by omega : t≤finish r a)
  have z := List.all_eq_true.mp (checked r a ⟨t,h⟩) i (List.mem_range.mpr hi)
  rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
  exact q.trim z.1.1 z.1.2

theorem Loaded.out (p : Loaded x j r a) :
    Signal (frame x 48) (j-65) (result r a) := by
  constructor
  · intro t ht
    rw [←Ruler.add]
    have s := p.pair (t:=48+t) (by unfold finish;omega)
    rwa [tone,phaseAt,if_neg (by omega),Nat.add_sub_cancel_left] at s
  have u := p.history (Nat.le_refl _)
  rw [endRows,finish,Ruler.add] at u
  exact u

end Rule30.HiddenTile.Buffer
