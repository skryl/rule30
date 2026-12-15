import Rule30.WatchHeadCanalChimeLeadDisplay

/-! Source-level erasure and prefix code. Every ternary letter
contributes three four-step blocks. Each block has at most one
high and its first and last cells are low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus successor)

inductive Blocks : Word → Prop
  | nil : Blocks []
  | push (d : Letter) {w : Word} (u : Blocks w) : Blocks (unitWord d ++ w)

theorem valid (xs : List Letter) : Blocks (lead xs) := by
  induction xs with
  | nil =>
    rw [lead,tag,List.append_assoc]
    exact .push .near (.push .near (.push .far .nil))
  | cons d xs ih =>
    rw [lead,unitCode,List.append_assoc,List.append_assoc]
    exact .push d (.push d (.push d ih))

def spaced : Word → Prop
  | [] | [_] => True
  | a::b::w => (a=true → b≠true) ∧ spaced (b::w)

theorem noPair {w : Word} (u : Blocks w) (a : Bool) : spaced (w++[a]) := by
  induction u with
  | nil => trivial
  | @push d v p ih =>
    cases v with
    | nil => cases d <;> simp [unitWord,spaced]
    | cons b w =>
      have s : spaced (b::(w++[a])) := ih
      cases d <;> simp only [unitWord,List.cons_append,List.nil_append]
      all_goals
        refine ⟨by decide,by decide,by decide,?_,s⟩
        simp

theorem spaced_drop (w : Word) (i : Nat) (h : spaced w) : spaced (w.drop i) := by
  induction i generalizing w with
  | zero => exact h
  | succ i ih =>
    cases w with
    | nil => trivial
    | cons b w =>
      apply ih
      cases w
      · trivial
      exact h.2

theorem avoids (v : Word) (h : spaced v) : Display.window v≠key := by
  match v with
  | [] | [_] | [_,_] => simp [Display.window,key]
  | [a,b,c] =>
    intro e
    obtain ⟨_,u,v,_⟩ := (show false=false ∧ a=true ∧ b=true ∧ c=false by
      simpa only [Display.window,key,Prod.mk.injEq] using e)
    exact h.1 u v
  | a::b::c::d::w =>
    intro e
    obtain ⟨_,u,v,_⟩ := (show a=false ∧ b=true ∧ c=true ∧ d=false by
      simpa only [Display.window,key,Prod.mk.injEq] using e)
    exact h.2.1 u v

theorem skip (d : Letter) (v : Word) (i : Nat) :
    state program (unitWord d ++ v) (4+i)=state program v i := by
  rw [state,plus]
  have h : iterateSource CTS.next (CTS.initial program (unitWord d ++ v)) 4=CTS.initial program v := by
    cases d <;> simp [iterateSource,CTS.next,CTS.initial,program,unitWord] <;> decide
  rw [h];rfl

theorem segment (d : Letter) (v : Word) (i : Nat) (l : i<4) :
    let c := state program (unitWord d++v) i
    c.tape=(unitWord d++v).drop i ∧ ¬target.marked c := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨rfl,fun h => Bool.false_ne_true (Option.some.inj h.2)⟩
  · cases d <;> refine ⟨?_,fun h => (by decide : (1:Nat)≠0) (congrArg Fin.val h.1)⟩ <;>
      simp [state,iterateSource,CTS.next,CTS.initial,program,unitWord]
  · cases d <;> refine ⟨?_,fun h => (by decide : (2:Nat)≠0) (congrArg Fin.val h.1)⟩ <;>
      simp [state,iterateSource,CTS.next,CTS.initial,program,unitWord]
  · cases d <;> refine ⟨?_,fun h => (by decide : (3:Nat)≠0) (congrArg Fin.val h.1)⟩ <;>
      simp [state,iterateSource,CTS.next,CTS.initial,program,unitWord]

theorem erased {w : Word} (u : Blocks w) (v : Word) :
    state program (w++v) w.length=CTS.initial program v ∧
    ∀i<w.length,(state program (w++v) i).tape=w.drop i ++ v ∧
      ¬target.marked (state program (w++v) i) := by
  induction u with
  | nil => exact ⟨rfl,fun i l => by simp at l⟩
  | @push d w u ih =>
    rw [List.length_append,show (unitWord d).length=4 by rfl,List.append_assoc,skip]
    refine ⟨ih.1,?_⟩
    intro i l
    by_cases p : i<4
    · have h := segment d (w++v) i p
      rw [←List.append_assoc,List.drop_append_of_le_length (by simp [unitWord];omega : i≤(unitWord d++w).length)] at h
      rwa [List.append_assoc] at h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    rw [skip,show (unitWord d++w).drop (4+j)=w.drop j from List.drop_append (l₁:=unitWord d) (l₂:=w) j]
    exact ih.2 j (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
