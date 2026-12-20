import Rule30.TrackSpoolSwitchPins

/-! Uniform slot widths for an arbitrary nonempty program word,
including both long and short outputs. Each mask is fixed by P,
the pass type and the indicated phase. All bits of a filled or
vacant slot are physical readings. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def capacity (P : Word) := (8*P.length+12)*((P.length+1)*(P.length+1))
def radius (P : Word) := 3*capacity P+1
def sample (f : Nat → Bool → Bool) (w : Word) :=
  Window.trim (List.ofFn fun i : Fin w.length => f i w[i])

variable {P w : Word} {p q y b : Bool} {n : Nat}

theorem long (P : Word) : text P true true [true]=Track.Shape.long P := by
  rw [text,if_pos rfl,List.flatMap_singleton]
  change (P.map some ++ [none] ++ [] ++ []).flatMap Weave.record=_
  rw [List.append_nil,List.append_nil,List.flatMap_append,List.flatMap_map]
  have e : (fun a : Bool => Weave.record (some a))=Track.Shape.bit := by funext b;cases b <;> rfl
  rw [e];rfl

theorem join (P : Word) (p y : Bool) (u v : Word) :
    text P p y (u++v)=text P p y u++text P p y v := by
  cases y <;> simp only [text,Bool.false_eq_true,↓reduceIte,Weave.input,Weave.middle,
    List.flatMap_append]

theorem empty (P : Word) (p y : Bool) : text P p y []=[] := by cases y <;> rfl

theorem header (a : P≠[]) (p y b : Bool) : true∈text P p y [b] := by
  have u (p y b : Bool) : true∈text [] p y [b] ∨ p && y && b := by
    cases p <;> cases y <;> cases b <;> decide
  by_cases q : (p && y && b)=true
  · simp at q
    rcases q with ⟨⟨rfl,rfl⟩,rfl⟩
    rw [long,Track.Shape.long]
    cases P with
    | nil => contradiction
    | cons c P =>
      rw [List.flatMap_cons]
      apply List.mem_append_left
      apply List.mem_append_left
      cases c <;> decide
  · have f : text P p y [b]=text [] p y [b] := by
      cases p <;> cases y <;> cases b <;> first | rfl | contradiction
    rw [f];exact (u _ _ _).resolve_right q

theorem wordSize (P : Word) (p y b : Bool) : (text P p y [b]).length≤8*P.length+12 := by
  have s (x : Word) (h : x.length≤12) : x.length≤8*P.length+12 := by omega
  cases p <;> cases y <;> cases b <;> try apply s; first | exact Nat.le_refl _ | exact (by decide : 8≤12)
  rw [long,Track.Shape.long_length];omega

theorem range (P : Word) (p y : Bool) (w : Word) :
    (text P p y w).length≤(8*P.length+12)*w.length := by
  induction w with
  | nil => simp [empty]
  | cons b w ih =>
    rw [show b::w=[b]++w from rfl,join,List.length_append,List.length_append,
      List.length_singleton,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (wordSize _ _ _ _) ih

theorem fit (P : Word) (p y : Bool) (l : w.length≤P.length+1) :
    (text P p y w).length≤capacity P := by
  have m := Nat.mul_le_mul_right (P.length+1) (show 1≤P.length+1 by omega)
  rw [Nat.one_mul] at m
  exact Nat.le_trans (range P p y w) (Nat.mul_le_mul_left _ (Nat.le_trans l m))

theorem pieceSize (P : Word) (p q : Bool) (w : Word) :
    ((Track.machine P).walk p q w).2.length≤(P.length+1)*w.length := by
  induction w generalizing q with
  | nil => simp [Weave.Machine.walk]
  | cons b w ih =>
    rw [Weave.Machine.walk]
    dsimp only
    rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm (_*_)]
    apply Nat.add_le_add _ (ih _)
    cases p <;> cases q <;> cases b <;> simp [Track.machine,Track.emit]

theorem supplied (P : Word) (p q b f y : Bool) :
    (text P f y (piece P p q b)).length≤capacity P := by
  cases b
  · apply fit
    cases q <;> simp [piece]
  rw [piece,if_pos rfl]
  exact Nat.le_trans (range P f y _)
    (Nat.mul_le_mul_left _ (Nat.le_trans (pieceSize _ _ _ _) (Nat.mul_le_mul_left _ (by omega))))

theorem vacant (a : P≠[]) (p y : Bool) (w : Word) :
    Window.trim (text P p y w)=text P p y w := by
  cases w with
  | nil => rw [empty];rfl
  | cons b w =>
    have g : true∈text P p y (b::w) := by
      rw [show b::w=[b]++w from rfl,join]
      exact List.mem_append_left _ (header a _ _ _)
    rw [Window.trim,if_pos (List.contains_iff_mem.mpr g)]

theorem recorded (a : P≠[]) (l : (text P p y w).length≤capacity P)
    {f : Nat → Bool → Bool} (e : ∀i,i<capacity P → ∀v,f i v=(v && b)) :
    sample f (text P p y w)=if b then text P p y w else [] := by
  let u := text P p y w
  have g : (List.ofFn fun i : Fin u.length => f i u[i])=u.map (fun v => v && b) := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.getElem_ofFn,List.getElem_map]
    exact e i (Nat.lt_of_lt_of_le (by simpa using h : i<u.length) l) _
  rw [sample,g]
  cases b
  · simp [Window.trim,List.contains_iff_mem]
  simpa [u] using vacant a p y w

end Rule30.TrackSpool.Switch
