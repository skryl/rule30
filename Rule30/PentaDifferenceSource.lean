import Rule30.PentaDifferenceWord

/-! After one more sweep a matching pair supplies four toggles. A
mismatch supplies one toggle and an emission. Their ordered composition
records the exact number of differences in an alternating run. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def compress (p : Pair) : Word :=
  if diff p then [true,false] else [true,true,true,true]
def lastRun : Word := [true,false,true,false,false,true]

theorem check {q r : Bool} {u v : Word}
    (h : phase (q.toNat+(produced u).length)=r ∧ highs q.toNat (produced u)=v) :
    Flow q u r v := by
  intro k e
  have l : phase k=phase q.toNat := by rw [e];cases q <;> rfl
  rw [equivalent l]
  refine ⟨?_,h.2⟩
  rw [←h.1,phase,phase,show (k+(produced u).length)%2=(q.toNat+(produced u).length)%2 by
    have := parity l;omega]

theorem second (s : Data) :
    Flow false (highs 0 (written s)) false (s.flatMap compress ++ lastRun) := by
  induction s with
  | nil => exact check ⟨rfl,rfl⟩
  | cons p s ih =>
    have e : Flow false (highs 0 (packet p)) false (compress p) := by
      rcases p with ⟨_|_,_|_⟩ <;> exact check ⟨rfl,rfl⟩
    rw [show written (p::s)=packet p ++ written s by simp [written,writes],
        concat,low (k:=0+(packet p).length) (by rw [(localWrite p).2.1]),
        List.flatMap_cons,List.append_assoc]
    exact e.join ih

theorem third (s : Data) (q : Bool) :
    Flow q (s.flatMap compress ++ lastRun) (q ^^ phase (errors s+3))
      (runs (!q) (errors s+2) 1) := by
  induction s generalizing q with
  | nil => cases q <;> exact check ⟨rfl,rfl⟩
  | cons p s ih =>
    rw [List.flatMap_cons,List.append_assoc,compress]
    have e : errors (p::s)=errors s+(diff p).toNat := by
      rw [errors,List.map_cons,List.count_cons];cases diff p <;> simp [errors]
    rw [e]
    cases d : diff p
    · rw [if_neg (by decide),Bool.toNat_false,Nat.add_zero]
      exact (show Flow q [true,true,true,true] q [] by cases q <;> exact check ⟨rfl,rfl⟩).join (ih q)
    rw [if_pos rfl,Bool.toNat_true]
    have a : Flow q [true,false] (!q) [!q] := by cases q <;> exact check ⟨rfl,rfl⟩
    have g := a.join (ih (!q))
    rw [show errors s+1+3=errors s+3+1 by omega,later,
      show (q ^^ (!phase (errors s+3)))=((!q) ^^ phase (errors s+3)) by cases q <;> simp,
      show errors s+1+2=errors s+2+1 by omega,runs,alt,opposite,later,
      show ((!(!q)) ^^ (!phase (errors s+2)))=((!(!(!q))) ^^ phase (errors s+2)) by
        cases q <;> simp]
    rw [show errors s+3=errors s+2+1 by omega,later] at g
    exact g

theorem count (s : Data) : Seen (sourceWord s) true (errors s+2) 1 := by
  let w := sourceWord s
  have g : Present w w.length false (highs 0 (written s)) := by
    have e := size s
    unfold w Present
    rw [sweepOne,low (k:=(sourceWord s).length) (by omega)]
    exact ⟨decide_eq_false (by omega),rfl⟩
  have v := (g.next (second s)).next (third s false)
  have e : (false ^^ phase (errors s+3))=phase (errors s+2+1) := by simp
  rw [e] at v
  exact ⟨_,v⟩

theorem correct (s : Data) : drains (sourceWord s) ↔ 0<errors s := by
  rw [criterion (count s)]
  simp [band]
  omega

theorem changes (s : Data) :
    0<errors s ↔ ∃ p∈s,diff p=true := by
  simp [errors,List.count_pos_iff,List.mem_map]

theorem equal (s : Data) :
    ¬drains (sourceWord s) ↔ ∀ p∈s,p.1=p.2 := by
  rw [correct,changes]
  constructor
  · intro h p m
    have g : diff p≠true := fun d => h ⟨p,m,d⟩
    rcases p with ⟨_|_,_|_⟩ <;> first | rfl | contradiction
  rintro h ⟨p,m,d⟩
  simp [diff,h p m] at d

end Rule30.Penta.Slant.Difference
