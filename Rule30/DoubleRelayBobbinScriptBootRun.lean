import Rule30.DoubleRelayBobbinScriptBootLoad

/-! Every rewind skips the initialization fields by ordinary reads, preserving all three generated register values before resuming the original interpreter. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot

set_option Elab.async false

theorem bypass (bs : Tape) (d : Bool) (a b c : Nat) (w t : Tape) :
    Travel bs ⟨.skip d,a,b,c,field w t⟩ ⟨pass d,a,b,c,t⟩ := by
  induction w with
  | nil => exact ⟨1,by decide,rfl⟩
  | cons h w ih =>
    have s : Travel bs ⟨.skip d,a,b,c,field (h::w) t⟩ ⟨.skip d,a,b,c,field w t⟩ :=
      ⟨2,by decide,by cases h <;> rfl⟩
    exact s.trans ih

theorem ignore (bs : Tape) (a b c k : Nat) (t : Tape) :
    Travel bs ⟨.ignore,a,b,c,Script.field k t⟩ ⟨.run .seek,a,b,c,t⟩ := by
  induction k with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ k ih =>
    have s : Travel bs ⟨.ignore,a,b,c,Script.field (k+1) t⟩
        ⟨.ignore,a,b,c,Script.field k t⟩ := ⟨1,by decide,rfl⟩
    exact s.trans ih

theorem rewind (x y k : Nat) (t : Tape) (a b c : Nat) (w : Tape) :
    Travel (attach x y k t) ⟨.run .home,a,b,c,w⟩ ⟨.run .seek,a,b,c,t⟩ := by
  let bs := attach x y k t
  have h : Travel bs ⟨.run .home,a,b,c,w⟩ ⟨.skip false,a,b,c,bs⟩ := ⟨1,by decide,rfl⟩
  exact h.trans ((bypass bs false a b c (digits x) (field (digits y) (Script.field k t))).trans
    ((bypass bs true a b c (digits y) (Script.field k t)).trans (ignore bs a b c k t)))

theorem instruction (x y k : Nat) (t : Tape) (s : Config PC) :
    Travel (attach x y k t) (embed s) (embed (step Script.program t s)) := by
  cases s with
  | mk q a b c w =>
    by_cases e : q=.home
    · subst q;exact rewind ..
    refine ⟨1,by decide,?_⟩
    cases q <;> try contradiction
    all_goals
      simp only [iterateSource,step,embed,program,lift,Script.program,Script.value,set] <;>
        (first | rfl | split <;> rfl)

theorem stop (s : Config PC) : stopped program (embed s) ↔ stopped Script.program s := by
  cases s with
  | mk q => cases q <;> simp [stopped,program,embed,lift,Script.program]

theorem run (x y k : Nat) (t : Tape) (s : Config PC) :
    Halts (step program (attach x y k t)) (stopped program) (embed s) ↔
      Halts (step Script.program t) (stopped Script.program) s := by
  constructor
  · rintro ⟨n,e⟩
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      obtain ⟨l,_,a⟩ := instruction x y k t s
      by_cases d : l≤n
      · rw [←Nat.add_sub_of_le d,append,a] at e
        obtain ⟨j,g⟩ := ih (n-l) (by omega) (step Script.program t s) e
        exact ⟨j+1,g⟩
      rw [show l=n+(l-n) by omega,append,stable _ e] at a
      rw [a] at e
      exact ⟨1,(stop _).mp e⟩
  rintro ⟨n,e⟩
  induction n generalizing s with
  | zero => exact ⟨0,(stop s).mpr e⟩
  | succ n ih => exact (instruction x y k t s).halts.mpr (ih _ e)

end Rule30.DoubleRelay.Bobbin.Script.Boot
