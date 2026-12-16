import Rule30.DoubleRelayBobbinTrackQuietTight

/-! Two high digits are separated by at least six lows. In any packet of
ten digits the first three form a one-hot word or vanish. In the second
case the last seven also form a one-hot word or vanish. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def Spaced : Nat → Word → Prop
  | d,[] => 6≤d
  | d,false::w => Spaced (d+1) w
  | d,true::w => 6≤d ∧ Spaced 0 w

private def Full (u : Word) := ∀ d, 6≤d → Spaced d u

private theorem join {d : Nat} {u v : Word} (a : Spaced d u) (b : Full v) :
    Spaced d (u++v) := by
  induction u generalizing d with
  | nil => exact b _ a
  | cons x u ih =>
    cases x
    · exact ih a
    exact ⟨a.1,ih a.2⟩

private theorem origin (w : Word) : Full (Weave.input w) := by
  induction w with
  | nil => exact fun _ e => e
  | cons x w ih =>
    intro d h
    rw [Weave.input,List.flatMap_cons]
    refine join ?_ ih
    cases x <;> simp [Weave.letter,Spaced,h] <;> omega

private theorem long {P : Word} (hP : P≠[]) (d : Nat) (h : 4≤d) :
    Spaced d (Shape.long P) := by
  induction P generalizing d with
  | nil => exact (hP rfl).elim
  | cons x u ih =>
    cases u with
    | nil =>
      cases x <;> simp [Shape.long,Shape.bit,Spaced] <;> omega
    | cons y v =>
      rw [Shape.long,List.flatMap_cons,List.append_assoc,←Shape.long]
      cases x <;> simp [Shape.bit,Spaced] <;> exact ⟨by omega,ih (by simp) _ (by decide)⟩

private theorem arm {P : Word} (hP : P≠[]) (i : Fin (Shape.table P).size) :
    Full ((Shape.table P).rules i) := by
  have a : (Shape.table P).rules i ∈ Shape.appendants P := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [Shape.fixed] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with g|g|g|g|g|g|g|g <;> rw [g] <;> intro d e
  all_goals first | exact long hP d (by omega) | (simp [Spaced] <;> omega)

theorem spacing {P : Word} (hP : P≠[]) (w : Word) (j : Nat) :
    ∃d, Spaced d (line (Shape.table P) (Weave.input w) j) := by
  induction j with
  | zero => exact ⟨6,origin w 6 (by decide)⟩
  | succ j ih =>
    obtain ⟨d,e⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick]
    cases a : line (Shape.table P) (Weave.input w) j with
    | nil => exact ⟨6,Nat.le_refl _⟩
    | cons b u =>
      rw [a] at e
      cases b
      · exact ⟨d+1,e⟩
      exact ⟨0,join e.2 (arm hP _)⟩

private theorem zeros {d n : Nat} {u : Word} (h : Spaced d u) (l : d+n≤6) :
    2^n ∣ number u := by
  induction n generalizing d u with
  | zero => simp
  | succ n ih =>
    cases u with
    | nil => exact Nat.dvd_zero _
    | cons b u =>
      cases b
      · rw [number,Bool.toNat_false,Nat.zero_add,Nat.pow_succ']
        exact Nat.mul_dvd_mul_left _ (ih h (by omega))
      have := h.1
      omega

theorem front {d n : Nat} {u : Word} (h : Spaced d u) (l : n≤7) :
    (∃v e, Spaced e v ∧ number u=2^n*number v) ∨
      (∃i t, i<n ∧ number u=2^i+2^n*t) := by
  induction n generalizing d u with
  | zero => exact .inl ⟨u,d,h,by simp⟩
  | succ n ih =>
    cases u with
    | nil => exact .inl ⟨[],d,h,by simp [number]⟩
    | cons b u =>
      rw [number,Nat.pow_succ']
      cases b
      · rw [Bool.toNat_false,Nat.zero_add]
        rcases ih (u:=u) (d:=d+1) h (by omega) with ⟨v,e,g,r⟩|⟨i,t,a,b⟩
        · exact .inl ⟨v,e,g,by rw [r,Nat.mul_assoc]⟩
        refine .inr ⟨i+1,t,by omega,?_⟩
        rw [b,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc]
      obtain ⟨t,r⟩ := zeros (n:=n) h.2 (by omega)
      exact .inr ⟨0,t,by omega,by rw [r,Bool.toNat_true,Nat.pow_zero,Nat.mul_assoc]⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
