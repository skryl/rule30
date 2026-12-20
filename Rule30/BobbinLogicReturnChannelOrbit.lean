import Rule30.BobbinLogicReturnChannelProgram

/-! Prescribe an arbitrary two-sweep cursor function using one word
of at most 29 letters between any two fixed operands. The second
sweep actually starts at the cursor left by the first sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act inv)
set_option Elab.async false

theorem two {s : Tape} (e : s.length=2) : ∃p q,s=[p,q] := by
  cases s with
  | nil => simp at e
  | cons p s =>
    cases s with
    | nil => simp at e
    | cons q s =>
      have k : s=[] := List.eq_nil_of_length_eq_zero (by simpa using e)
      exact ⟨p,q,by rw [k]⟩

/-- Solve both coordinates around arbitrary fixed side words. -/
theorem around (l r : Tape) (d : Digit) (f : Digit → Digit) :
    ∃w : Tape,w.length≤29 ∧ ∀p q,act (l++w++r) [p,q]=[p+d,q+f p] := by
  let z := inv 2 l++program d f++inv 2 r
  obtain ⟨a,b,c⟩ := complete z
  refine ⟨program a b,size _ _,fun p q => ?_⟩
  have e : act z (act l [p,q])=act (program a b) (act l [p,q]) := by
    obtain ⟨x,y,h⟩ := two (s:=act l [p,q]) (Action.length ..)
    rw [h,c]
  have g : (act (program d f) [p,q]).length=2 := Action.length ..
  rw [Action.append,Action.append,←e]
  unfold z
  rw [Action.append _ (inv 2 r),Action.append (inv 2 l),←Action.append l,
    (Action.inverse l [p,q] 2 rfl).1,←Action.append (inv 2 r),
    (Action.inverse r _ 2 g).2,realized]

theorem second {p q t : Digit} {w : Tape} (h : act w [p,q]=[q,t]) :
    (turns ⟨p,w⟩ 2).write=t := by
  rw [act,act,List.cons.injEq,List.cons.injEq] at h
  change (send (send p w).write (send p w).ones).write=t
  rw [h.1,h.2.1]

/-- The first next phase is any fixed shift of p. The second can
be any function of p, including a noninvertible one. -/
theorem feedback (l r : Tape) (d : Digit) (g : Digit → Digit) :
    ∃w : Tape,w.length≤29 ∧ ∀p,
      (turn ⟨p,l++w++r⟩).write=p+d ∧ (turns ⟨p,l++w++r⟩ 2).write=g p := by
  obtain ⟨w,e,h⟩ := around l r d (fun p => g p-(p+d))
  refine ⟨w,e,fun p => ?_⟩
  have z := h p (p+d)
  rw [show ∀i j : Digit,i+(j-i)=j by decide] at z
  exact ⟨(List.cons.inj z).1,second z⟩

def circuit (g : Digit → Digit) := select (fun p => g p-p)

theorem circuitOK (g : Digit → Digit) (p : Digit) :
    (turns ⟨p,circuit g⟩ 2).write=g p := by
  apply second (q:=p)
  rw [circuit,selectOK,show ∀i j : Digit,i+(j-i)=j by decide]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
