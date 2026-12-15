import Rule30.WatchHeadCanalPriority

/-! When the first candidate fails, the actual Queue clock
visits phase one and returns to phase zero after 54 ordinary
ticks. The second tap is read before the duration of that
command has been used. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
open Common (copy)

def goal : Plan.Target :=
  ⟨copy,⟨0,by decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide⟩

def source (a b : Bool) := CTS.initial copy (tape a b)

variable (n : Nat) (a b : Bool)

theorem loaded : (sender n a b).Loaded copy := header n a b

theorem firstHead :
    let c := sender n a b
    (c.Mark 2 0 (c.row 0) ↔ a=true) ∧ c.row 0 (c.tap 1)=(!a) ∧
    ∀ d, c.RawMove (Fast.shape copy) (c.row 0) d ↔ d=if a then 3073 else 3 := by
  intro c
  refine ⟨((sender n a b).mark (p:=goal)
    ((sender n a b).start (p:=copy) (w:=tape a b) rfl)).symm.trans ?_,?_,?_⟩
  · simp [goal,Plan.Target.marked,CTS.initial,tape]
  · rw [Fast.Clock.zero,show c=sender n a b from rfl,(focus n a b).1]
    exact (pin n a b).1
  intro d
  rw [((sender n a b).rawMove (loaded n a b) (n:=0) (j:=0) (b:=a) (w:=[false,b]) rfl d)]
  rw [show cost copy 0 a [false,b]=(if a then 3073 else 3) by cases a <;> cases b <;> decide +kernel]

theorem visits :
    let c := sender n false b
    c.RawMove (Fast.shape copy) (c.row 0) 3 ∧
    c.State (CTS.next (source false b)) 3 ∧ ¬c.Mark 2 0 (c.row 3) ∧
    c.RawMove (Fast.shape copy) (c.row 3) 24 ∧
    c.State (CTS.next (CTS.next (source false b))) 27 ∧
    c.E+27=launch 6 [b] := by
  intro c
  have g : c.E+3=launch 3 [false,b] := by
    change launch 0 (tape false b)+3=_
    cases b <;> decide +kernel
  have f : c.E+27=launch 6 [b] := by
    change launch 0 (tape false b)+27=_
    cases b <;> decide +kernel
  have e : c.State (CTS.next (source false b)) 3 := ⟨3,rfl,g⟩
  refine ⟨((firstHead n false b).2.2 3).mpr rfl,e,?_,
    (c.rawMove (loaded n false b) g 24).mpr rfl,⟨6,rfl,f⟩,f⟩
  intro h
  exact (by decide : (1:Nat)≠0) (congrArg Fin.val ((c.mark (p:=goal) e).mpr h).1)

theorem secondHead :
    let c := sender n false b
    (c.Mark 2 0 (c.row 27) ↔ b=true) ∧ c.P*27=54 ∧ c.row 27 (c.tap 7)=b ∧
    ∀ d, c.RawMove (Fast.shape copy) (c.row 27) d ↔ d=if b then 3136 else 192 := by
  intro c
  obtain ⟨_,_,_,_,g,h⟩ := visits n b
  refine ⟨(c.mark (p:=goal) g).symm.trans ?_,rfl,?_,?_⟩
  · exact ⟨fun f => Option.some.inj f.2,fun e => ⟨by cases b <;> rfl,congrArg some e⟩⟩
  · rw [show c=sender n false b from rfl,(focus n false b).2]
    change run (board n false b) 54 (site n+49+↑(54:Nat))=b
    rw [show site n+49+↑(54:Nat)=site n+103 by omega,(pin n false b).2]
  intro d
  rw [c.rawMove (loaded n false b) h]
  cases b <;> rfl

theorem target : Halts CTS.next goal.marked (source a b) ↔ a=true ∨ b=true := by
  constructor
  · intro h
    cases a
    · cases b
      · have e : tape false false=Common.tape false := rfl
        have f : ¬Common.marked goal false := by
          rintro ⟨i,g⟩
          have z (s : CTS.Config copy) (j : Nat) (q : true∉s.tape) :
              ¬goal.marked (iterateSource CTS.next s j) := by
            induction j generalizing s with
            | zero => exact fun r => q (List.mem_of_mem_head? r.2)
            | succ j ih =>
              apply ih
              rw [CTS.next]
              split
              · exact q
              rename_i u v t
              simp [t] at q
              cases u <;> simp_all
          exact z _ i (by simp [goal,CTS.initial,Common.tape]) g
        exact False.elim (f h)
      exact .inr rfl
    exact .inl rfl
  rintro (rfl|rfl)
  · exact ⟨0,rfl,rfl⟩
  cases a
  · exact ⟨2,rfl,rfl⟩
  exact ⟨0,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
