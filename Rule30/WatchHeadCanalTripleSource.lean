import Rule30.WatchHeadCanalTripleTable

/-! A one in the middle position is unmarked and genuinely
appends a nonempty word. On a negative tape only zeros remain
after that command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
open Compass.Pulse (Word)

def source (h : Nat) (a b c : Bool) := CTS.initial (prog h) (tape a b c)
def out (h : Nat) (b : Bool) := if b then zeros h else []
def middle (h : Nat) (b c : Bool) : CTS.Config (prog h) :=
  ⟨⟨1,by change 1<2;decide⟩,[b,c]⟩
def last (h : Nat) (b c : Bool) : CTS.Config (prog h) :=
  ⟨(goal h).mark,c::out h b⟩
def marked (h : Nat) (a b c : Bool) :=
  Halts CTS.next (goal h).marked (source h a b c)

variable (h n : Nat) (a b c : Bool)

theorem before : CTS.next (source h false b c)=middle h b c ∧
    CTS.next (middle h b c)=last h b c ∧
    ¬(goal h).marked (source h false b c) ∧ ¬(goal h).marked (middle h b c) ∧
    ((goal h).marked (last h b c) ↔ c=true) := by
  refine ⟨rfl,by cases b <;> simp [CTS.next,middle,last,goal,out,prog],?_,?_,?_⟩
  · exact fun g => Bool.false_ne_true (Option.some.inj g.2)
  · exact fun g => (by decide : (1:Nat)≠0) (congrArg Fin.val g.1)
  exact ⟨fun g => Option.some.inj g.2,fun e => ⟨rfl,congrArg some e⟩⟩

theorem write : (last h true c).tape=c::List.replicate (h+1) false ∧
    (last h true c).tape.length=h+2 ∧
    (last h false c).tape=[c] := by simp [last,out,zeros]

private theorem noOne (s : CTS.Config (prog h)) (j : Nat) (q : true∉s.tape) :
    ¬(goal h).marked (iterateSource CTS.next s j) := by
  induction j generalizing s with
  | zero => exact fun r => q (List.mem_of_mem_head? r.2)
  | succ j ih =>
    apply ih
    rw [CTS.next]
    split
    · exact q
    rename_i a v t
    simp [t] at q
    cases a <;> simp_all

theorem absent : ¬marked h false b false := by
  rintro ⟨i,e⟩
  obtain ⟨q,r,u,v,_⟩ := before h b false
  cases i with
  | zero => exact u e
  | succ i =>
    rw [iterateSource,q] at e
    cases i with
    | zero => exact v e
    | succ i =>
      rw [iterateSource,r] at e
      exact noOne h _ _ (by cases b <;> simp [last,out,zeros]) e

theorem sourceVerdict : marked h a b c ↔ a=true ∨ c=true := by
  constructor
  · intro g
    cases a
    · cases c
      · exact False.elim (absent h b g)
      exact .inr rfl
    exact .inl rfl
  rintro (rfl|rfl)
  · exact ⟨0,rfl,rfl⟩
  cases a
  · obtain ⟨q,r,_,_,e⟩ := before h b true
    refine ⟨2,?_⟩
    rw [iterateSource,q,iterateSource,r,iterateSource]
    exact e.mpr rfl
  exact ⟨0,rfl,rfl⟩

theorem exact : Watched.alarm.eventually ((code n).row (tape a b c)) ↔
    Halts CTS.next (goal h).marked (source h a b c) := by
  rw [placed,decision,←sourceVerdict h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
