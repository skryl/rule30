import Rule30.BobbinLogicReturnChannelPaths
import Rule30.BobbinLogicEnergyResult

/-! A single finite word can set independent finite cursor histories
for the five initial phases. Each history except its first transition
is arbitrary. The binary source is still live at every requested
sweep, certified with a further nonconstant transition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel.Paths
open Action (act inv)
set_option Elab.async false

theorem around (l r : Tape) (n : Nat) (d : Digit) (u v : Digit → Tape)
    (a : ∀i,(u i).length=n) (b : ∀i,(v i).length=n) :
    ∃w,∀i,act (l++w++r) (i::u i)=(i+d)::v i := by
  obtain ⟨z,h⟩ := all n d u v a b
  refine ⟨inv (n+1) l++z++inv (n+1) r, fun i => ?_⟩
  have f : (i::u i).length=n+1 := by rw [List.length_cons,a]
  have g : ((i+d)::v i).length=n+1 := by rw [List.length_cons,b]
  rw [Action.append,Action.append l,Action.append _ (inv (n+1) r),
    Action.append (inv (n+1) l),←Action.append l,
    (Action.inverse l _ _ f).1,h,←Action.append (inv (n+1) r),
    (Action.inverse r _ _ g).2]

def Live (s : State) (z : Tape) :=
  ∀k,k<z.length → z[k]?=some (turns s k).write ∧ (turns s k).ones≠[]

theorem runs {w : Tape} {p : Digit} {v : Tape}
    (h : act w (p::(v++[0]))=v++[0,1]) : Live ⟨p,w⟩ (p::v) := by
  induction v generalizing w p with
  | nil =>
    intro k a
    have e : k=0 := by simp at a;exact a
    subst k
    refine ⟨rfl,?_⟩
    change w≠[]
    intro y
    rw [y,Action.none] at h
    exact (by decide : (0 : Digit)≠1) (List.cons.inj (List.cons.inj h).2).1
  | cons q v ih =>
    rw [List.cons_append,List.cons_append,act,List.cons.injEq] at h
    have e : turn ⟨p,w⟩=⟨q,(send p w).ones⟩ := by
      change send p w=_
      rw [←h.1]
    have next := ih h.2
    intro k a
    cases k with
    | zero =>
      refine ⟨rfl,?_⟩
      have b := (next 0 (by simp)).2
      change (send p w).ones≠[] at b
      change w≠[]
      intro y
      exact b (by rw [y];rfl)
    | succ i =>
      rw [List.getElem?_cons_succ,Nat.add_comm,turns.add,show turns ⟨p,w⟩ 1=_
        from e]
      exact next i (Nat.lt_of_succ_lt_succ a)

/-- The middle word w is shared by every input p. All source tapes
differ solely in the count of trailing zeroes. -/
theorem schedule (l r : Tape) (n : Nat) (d : Digit) (f : Digit → Tape)
    (a : ∀i,(f i).length=n) :
    ∃w,∀i,Live (scan 0 (Energy.literal i (l++w++r))) (i::(i+d)::f i) := by
  obtain ⟨w,h⟩ := around l r (n+2) d
    (fun i => (i+d)::(f i++[0])) (fun i => f i++[0,1])
    (by intro i;simp [a]) (by intro i;simp [a])
  refine ⟨w,fun i => ?_⟩
  rw [Energy.install]
  exact runs (h i)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel.Paths
