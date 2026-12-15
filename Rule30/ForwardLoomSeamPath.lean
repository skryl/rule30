import Rule30.ForwardLoomSeam

namespace Rule30.ForwardLoom.Seam

variable {s u v : State} {m n : Nat} (h : Path s m u)
include h

theorem Path.join (f : Path u n v) : Path s (m+n) v := by
  constructor
  · rw [combine,h.same,f.same]
  intro t l
  by_cases e : t<m
  · exact h.clear t e
  rw [show t=m+(t-m) by omega,combine,h.same]
  exact f.clear _ (by omega)

theorem Path.reports (f : First u n) : First s (m+n) := by
  refine ⟨by rw [combine,h.same];exact f.1,?_⟩
  exact (h.join (show Path u n (after u n) from ⟨rfl,f.2⟩)).clear

theorem Path.silent (f : Safe u) : Safe s := by
  intro t
  by_cases e : t<m
  · exact h.clear _ e
  rw [show t=m+(t-m) by omega,combine,h.same]
  exact f _

omit h

private theorem group (b : Bool) (w z : Word) :
    Path (node false (b::false::true::false::(w++z))) 4
      (node false (w ++ (z++(opt b++pad)))) := by
  constructor
  · cases b <;> simp [after,iterateSource,node,phase,CTS.next,program,opt,pair,pad,List.append_assoc] <;> decide
  intro t l
  match t with
  | 0 => cases b <;> simp [marked,issued,node,after,iterateSource,phase,program,pair]
  | 1 => cases b <;> exact (show ([] : Word)≠[true,true] by decide)
  | 2 => cases b <;> exact (show pad≠[true,true] by decide)
  | 3 => cases b <;> exact (show ([] : Word)≠[true,true] by decide)
  | _+4 => omega

private theorem terminal (z : Word) :
    Path (node false (true::false::false::false::z)) 4 (node false (z++pair)) := by
  constructor
  · simp [after,iterateSource,node,phase,CTS.next,program,pair] <;> decide
  intro t l
  match t with
  | 0 => exact (show pair≠[true,true] by decide)
  | 1 => exact (show ([] : Word)≠[true,true] by decide)
  | 2 => exact (show ([] : Word)≠[true,true] by decide)
  | 3 => exact (show ([] : Word)≠[true,true] by decide)
  | _+4 => omega

theorem pass (w z : Word) :
    Path (node false (raw w++z)) (steps w) (node false (z++train w)) := by
  induction w generalizing z with
  | nil => exact terminal z
  | cons b w ih =>
    rw [steps,List.length_cons,Nat.mul_succ,show 4*w.length+4+4=4+steps w by unfold steps;omega,
      raw,train,←List.append_assoc]
    exact (group b (raw w) z).join (ih _)

theorem firstPass (w : Word) :
    Path (start w) (steps w) (entry false w 0) := by
  have r := pass w []
  rw [List.append_nil,List.nil_append] at r
  rw [entry,pile,List.append_nil]
  exact r


theorem raw_issue (u v : Word) :
    issued (after (start (u++v)) (4*u.length))=opt (v.head?.getD true) := by
  suffices h : ∀z,issued (after (node false (raw (u++v)++z)) (4*u.length))=
      opt (v.head?.getD true) by
    have e := h []
    rw [List.append_nil] at e
    exact e
  induction u with
  | nil =>
    intro z
    cases v with
    | nil => rfl
    | cons b v => cases b <;> rfl
  | cons b u ih =>
    intro z
    rw [List.cons_append,raw,List.length_cons,Nat.mul_succ,Nat.add_comm,combine]
    simp only [List.cons_append]
    rw [(group b _ _).same]
    exact ih _

end Rule30.ForwardLoom.Seam
