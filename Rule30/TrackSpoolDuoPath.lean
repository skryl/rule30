import Rule30.TrackSpoolDuoTwinPairStep

/-! A raw slot may contain an arbitrary number of junk and
shadow symbols. Only the initial separator slot can ever emit
a real separator or report. This invariant eliminates the need
to rescan every prefix before a broadcast release. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 400000

abbrev Cell (n : Nat) := Twin.Cell (Fin n)
abbrev Tape (n : Nat) := List (Sym (Cell n))

variable {n : Nat} (p : Program (Fin n))
  {v u : Tape n}

def clean : Sym (Cell n) → Prop
  | .cell _ (.seam _) | .cell _ (.report _ _) => False
  | _ => True

def Clear (v : Tape n) := ∀t∈v,clean t

theorem clearAppend : Clear (u++v) ↔ Clear u ∧ Clear v := by
  simp only [Clear,List.mem_append]
  constructor
  · exact fun f => ⟨fun t e => f t (Or.inl e),fun t e => f t (Or.inr e)⟩
  rintro ⟨a,b⟩ t (h|h)
  · exact a t h
  exact b t h

theorem clearJunk (m : Nat) : Clear (List.replicate m (Sym.junk : Sym (Cell n))) := by
  intro t e
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp e
  trivial

theorem clearCons {t : Sym (Cell n)} : Clear (t::v) ↔ clean t ∧ Clear v := by
  simp [Clear]

theorem cleanCell (l : Lane) (t : Sym (Cell n)) (h : clean t) :
    Clear (Track.expand (Twin.controller p) ((Twin.symbols n).extra (Twin.controller p)) l t) := by
  have e : Clear ([] : Tape n) := by simp [Clear]
  cases t with
  | junk => exact clearJunk _
  | last | guard | shadow _ =>
    simp only [Track.expand,Track.parts,clearCons,clearAppend,clearJunk,clean,e,List.map_nil,and_self]
  | cell b z =>
    cases z with
    | seam _ | report _ _ => contradiction
    | held q a =>
      simp only [Track.expand,Track.parts,Twin.controller,Twin.out,Track.mark,clearCons,
        clearAppend,clearJunk,clean,e,List.map_nil,and_self]
    | token q a =>
      cases k : Twin.mode (p q) <;> cases z : Twin.hit (Twin.axis (p q)) a <;>
        simp [Track.expand,Track.parts,Twin.controller,Twin.out,Twin.duplicate,k,z,
          Track.mark,clearCons,clearAppend,clearJunk,clean,e]

def table (m : Mode) := expandAt (Twin.symbols n) (Twin.controller p) m

def pass (m : Mode) (q : Bool) := walk (Twin.controller p) (table p m) q

theorem clearPass (m : Mode) (q : Bool) (h : Clear v) : Clear (pass p m q v) := by
  induction v generalizing q with
  | nil => exact h
  | cons t v ih =>
    rw [pass,walk,clearAppend]
    exact ⟨cleanCell p _ _ (h t List.mem_cons_self),
      ih _ (fun x e => h x (List.mem_cons_of_mem _ e))⟩

def Quiet (v : Tape n) := ∀t∈v,event (Twin.controller p) t=false

theorem silent (g : Aligned (Twin.controller p) .broadcast v) (h : Clear v) :
    Quiet p v := by
  intro t e
  have b := h t e
  cases t with
  | cell lead x =>
    have l := g lead x e
    cases x with
    | seam _ | report _ _ => contradiction
    | held _ _ => rfl
    | token q a =>
      change Twin.mode (p q)=.broadcast at l
      cases k : p q <;> rw [k] at l <;> contradiction
  | _ => rfl

theorem quietAppend : Quiet p (u++v) ↔ Quiet p u ∧ Quiet p v := by
  simp only [Quiet,List.mem_append]
  constructor
  · exact fun f => ⟨fun t e => f t (Or.inl e),fun t e => f t (Or.inr e)⟩
  rintro ⟨a,b⟩ t (h|h)
  · exact a t h
  exact b t h

theorem idle (q : Bool) (h : Quiet p v) : carry (Twin.controller p) q v=q := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [carry,h t List.mem_cons_self,Bool.xor_false]
    exact ih (fun x e => h x (List.mem_cons_of_mem _ e))

end Rule30.TrackSpool.Duo.Twins.Path
