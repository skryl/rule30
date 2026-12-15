import Rule30.ForwardLoomSeamSignal

/-! At a populated optional slot, the 01 at the input is exactly
the next source pair. Its second command emits one of two words.
Both outcomes can be read directly from the ordinary row. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

variable {u v : Word} {q : Bool} {n : Nat}
    (h : Prefix u q n) (a : arg v=true)

include h a

theorem Prefix.slot :
    let w := u++v
    let c := after (start w) (age w u n)
    let x := run (seed w) (readTime u)
    c.tape.take 2=optional x ∧ optional x=pair ∧ issued c=[] ∧
      issued (after c 1)=if q then loop else [true,true] := by
  have r := h.delivery v
  have j := r.2.2.2.2.2.1
  rw [raw_issue,show v.head?.getD true=true from a] at j
  dsimp only
  rw [(h.path v).same,j]
  cases v with
  | nil => exact ⟨rfl,rfl,rfl,issue q (pile n)⟩
  | cons b v =>
    have e : b=true := a
    subst b
    exact ⟨rfl,rfl,rfl,issue q (pad++train v++pile n)⟩

theorem Prefix.ordinary (e : q=true) :
    let w := u++v
    let t := date u.length
    let y := run (seed w) t
    returned y=loop ∧ returned y=issued (after (start w) (whereAt w u.length)) ∧
      (∀s≤t,¬alarm.fires (run (seed w) s)) := by
  subst q
  obtain ⟨x,r,f⟩ := h.ready v
  rw [a] at f
  obtain ⟨z,g,_,k,b⟩ := enabled _ r (ahead v)
  have p := f.trans k
  have l : date u.length=readTime u+16 := by unfold date shift readTime;omega
  rw [←l] at p
  have s := (h.slot a).2.2.2
  dsimp only
  rw [p.eq,b,←h.position v,combine,s]
  refine ⟨rfl,rfl,?_⟩
  intro i d
  by_cases lt : i<date u.length
  · exact p.silent _ lt
  rw [show i=date u.length by omega,p.eq,alarm_iff]
  have j := (bank_data g (stay v)).1
  simp [j]

theorem Prefix.reserved (e : q=false) :
    let w := u++v
    let t := date u.length
    First (start w) (whereAt w u.length) ∧ Sent (seed w) t ∧
      flag (run (seed w) t)=issued (after (start w) (whereAt w u.length)) := by
  subst q
  obtain ⟨x,r,f⟩ := h.ready v
  rw [a] at f
  have k := Sent.prepend f (trigger _ r (ahead v))
  have l : date u.length=readTime u+16 := by unfold date shift readTime;omega
  rw [←l] at k
  dsimp only
  rw [←h.position v]
  refine ⟨(h.path v).reports ?_,k,?_⟩
  · cases v with
    | nil => exact reject (pile n)
    | cons b v =>
      have u : b=true := a
      subst b
      exact reject (pad++train v++pile n)
  rw [combine,(h.slot a).2.2.2,k.2]
  rfl

end Rule30.ForwardLoom.Seam
