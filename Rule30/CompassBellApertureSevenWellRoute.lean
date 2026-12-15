import Rule30.CompassBellApertureSevenWellTicket

/-!
A pass can include one ticket with either appendant. On both
sides it is a concatenation of ordinary unmarked token reads.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary)

variable {P : Profile}

abbrev Event := Option (Bool × Bool)
def quiet (σ : Engine P) (a b : Config σ) := ∃ n, (scanner σ).Clear a n b
def Journey (σ : Engine P) : Event → Config σ → Config σ → Prop
  | none => quiet σ
  | some (b,e) => Exposure σ b e

def Via (σ : Engine P) (ev : Event) (p : Phase) (x : Tape) (q : Phase) (y : Tape) :=
  ∀ w : Tape, Journey σ ev ((scanner σ).state p (x++w)) ((scanner σ).state q (w++y))

variable {σ : Engine P} {ev : Event} {x y z u : Tape} {p q r : Phase}
  {a b c : Config σ}

theorem Journey.pre (h : Journey σ ev b c) (k : Journey σ none a b) :
    Journey σ ev a c := by
  obtain ⟨_,w⟩ := k
  rcases ev with _|⟨v,e⟩
  · obtain ⟨_,l⟩ := h;exact ⟨_,w.add l⟩
  exact Exposure.before h w

theorem Journey.post (h : Journey σ ev a b) (k : Journey σ none b c) :
    Journey σ ev a c := by
  obtain ⟨_,w⟩ := k
  rcases ev with _|⟨v,e⟩
  · obtain ⟨_,l⟩ := h;exact ⟨_,l.add w⟩
  exact Exposure.after h w

theorem via (h : (scanner σ).Pass p x q y) : Via σ none p x q y := by
  intro w
  obtain ⟨_,_,l⟩ := h w
  exact ⟨_,l⟩

theorem Via.pre (h : Via σ ev q z r u) (k : Via σ none p x q y) :
    Via σ ev p (x++z) r (y++u) := by
  intro w
  have v := h (w++y)
  have l := k (z++w)
  simp only [List.append_assoc] at v l ⊢
  exact v.pre l

theorem Via.post (h : Via σ ev p x q y) (k : Via σ none q z r u) :
    Via σ ev p (x++z) r (y++u) := by
  intro w
  have v := h (z++w)
  have l := k (w++y)
  simp only [List.append_assoc] at v l ⊢
  exact v.post l

theorem Via.run (h : Via σ ev p x q y) :
    Journey σ ev ((scanner σ).state p x) ((scanner σ).state q y) := by
  simpa only [List.nil_append,List.append_nil] using h []

theorem issue (σ : Engine P) (b e : Bool) :
    Via σ (some (b,e)) 1 (marked b) 1 (send (b ^^ e)) := by
  have x : (scanner σ).Pass 1 [beginTap] 0 [] := item σ 1 beginTap (by simp)
  have u : (scanner σ).Pass 0 [endTap] 1 [] := item σ 0 endTap (by simp)
  intro w
  obtain ⟨_,_,h⟩ := x (ticket b::endTap::w)
  obtain ⟨_,_,k⟩ := u (w++send (b ^^ e))
  have r := process σ b e (endTap::w)
  simp only [marked,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at h k r ⊢
  exact (r.before h).after k

theorem splitParts (n m : Nat) (f : Nat → Tape) :
    parts (n+m) f=parts n f++parts m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [parts]
  | succ m ih =>
    rw [←Nat.add_assoc,more,ih,more,List.append_assoc]

theorem splitCells (n m : Nat) (f : Nat → Token) :
    cells (n+m) f=cells n f++cells m (fun i => f (n+i)) := splitParts _ _ _

theorem cellsEq {n : Nat} {u v : Nat → Token} (h : ∀ i<n,u i=v i) :
    cells n u=cells n v := congr (fun i l => by simp only [h i l])

def copyTo (t : Time) (i : Scan.Digit) := dc t i i

theorem constant (σ : Engine P) (t : Time) (v : Scan.Digit) :
    Via σ none 1 [datum t v] 1 [copyTo t v] :=
  via (hold σ 1 (di t v v) (by simp) rfl)

theorem strand (σ : Engine P) (t : Time) (n : Nat) (x : Scan.Line) :
    Via σ none 1 (cells n (fun i => datum t (x i))) 1
      (cells n (fun i => copyTo t (x i))) :=
  via (copy σ _ _ _ _ (fun i => hold σ 1 (di t (x i) (x i)) (by simp) rfl))

end Rule30.Watched.Control.Seven.Edge.Well
