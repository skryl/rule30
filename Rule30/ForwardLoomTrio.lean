import Rule30.ForwardLoomSpurWalker
import Rule30.DoubleRelayBobbinTrackThree

/-! Seven to thirteen commands between successive highs. Keep
the number of lows since the last high through every deletion
and across every append. Six virtual lows precede the first X. -/
namespace Rule30.ForwardLoom.Trio
open HiddenTile.Ivy
open Fifo (Word line config)
open DoubleRelay.Bobbin
open Spur (Bits heads)
set_option Elab.async false

def lag (b : Bits) : Nat → Nat
  | 0 => 6
  | k+1 => if b k then 0 else lag b k + 1

def Spaced (b : Bits) :=
  (b 0=true ∨ b 1=true ∨ ∀i,b i=false) ∧
    ∀k,b k=true → 6≤lag b k ∧ lag b k≤12

def Clear : Nat → Word → Prop
  | d,[] => 6≤d ∧ d≤9
  | d,false::w => Clear (d+1) w
  | d,true::w => (6≤d ∧ d≤12) ∧ Clear 0 w

def Whole (w : Word) := ∀d,6≤d → d≤9 → Clear d w

theorem append {d : Nat} {u v : Word} (a : Clear d u) (h : Whole v) :
    Clear d (u++v) := by
  induction u generalizing d with
  | nil => exact h d a.1 a.2
  | cons x u ih =>
    cases x
    · exact ih a
    exact ⟨a.1,ih a.2⟩

theorem blank : Whole [] := fun _ a h => ⟨a,h⟩

theorem input (w : Word) : Whole (Weave.input w) := by
  induction w with
  | nil => exact blank
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons]
    intro d a h
    refine append ?_ ih
    cases b <;> simp [Weave.letter,Clear] <;> omega

def tagged (w : Word) := Weave.middle (w.map some++[none])

theorem records (w : Word) (ne : w≠[]) (d : Nat) (a : 4≤d) (h : d≤9) :
    Clear d (tagged w) := by
  induction w generalizing d with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil => cases b <;> simp [tagged,Weave.middle,Weave.record,Clear] <;> omega
    | cons c w =>
      change Clear d (Weave.record (some b) ++ tagged (c::w))
      cases b
      · simp only [Weave.record,List.cons_append,List.nil_append,Clear]
        exact ⟨by omega,ih (by simp) _ (by decide) (by decide)⟩
      simp only [Weave.record,List.cons_append,List.nil_append,Clear]
      exact ⟨by omega,ih (by simp) _ (by decide) (by decide)⟩

theorem script (w : Word) (h : w≠[]) : Whole (tagged w) :=
  fun d a b => records w h d (by omega) b

variable {P : Word} (hp : 0<P.length)
open Track.Shape (table)

include hp in
theorem all_rules (i : Fin (table P).size) : Whole ((table P).rules i) := by
  have v : i.val<8 := i.isLt
  have h : i=⟨0,by change _<8;decide⟩ ∨ i=⟨1,by change _<8;decide⟩ ∨ i=⟨2,by change _<8;decide⟩ ∨
      i=⟨3,by change _<8;decide⟩ ∨ i=⟨4,by change _<8;decide⟩ ∨ i=⟨5,by change _<8;decide⟩ ∨
      i=⟨6,by change _<8;decide⟩ ∨ i=⟨7,by change _<8;decide⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact script [false] (by decide)
  · exact script [true] (by decide)
  · exact input [false]
  · exact input [true]
  · exact script [false] (by decide)
  · change Whole (Weave.middle (((P.map some++[none])++[])++[]))
    rw [List.append_nil,List.append_nil]
    exact script P (List.length_pos_iff.mp hp)
  · exact blank
  · exact blank

abbrev raw (P w : Word) := heads (table P) (Weave.input w)

include hp in
theorem all_time (w : Word) (k : Nat) :
    let u := line (table P) (Weave.input w) k
    u=[] ∨ Clear (lag (raw P w) k) u := by
  induction k with
  | zero => exact .inr (input w 6 (by decide) (by decide))
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Fifo.tick,lag,raw,heads]
    cases e : line (table P) (Weave.input w) k with
    | nil => exact .inl rfl
    | cons b u =>
      rw [e] at ih
      have a := ih.resolve_left (by simp)
      right
      cases b
      · exact a
      exact append a.2 (all_rules hp _)

include hp in
theorem spaced (w : Word) : Spaced (raw P w) := by
  constructor
  · cases w with
    | nil =>
      right;right;intro k
      have e : line (table P) (Weave.input []) k=[] := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Fifo.tick,ih];rfl
      rw [raw,heads,e];rfl
    | cons a w => cases a <;> first | exact .inl rfl | exact .inr (.inl rfl)
  intro k h
  have z := all_time hp w k
  dsimp only at z
  unfold raw heads at h
  cases e : line (table P) (Weave.input w) k with
  | nil => rw [e] at h;contradiction
  | cons b u =>
    rw [e] at h z
    change b=true at h
    subst b
    exact (z.resolve_left (by simp)).1

end Rule30.ForwardLoom.Trio
