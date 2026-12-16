import Rule30.PentaModel

/-! A legal controller has at most one successor. The wrap bit fixes
the cut. A final broadcast letter, when present, admits at most one
incoming state. -/
namespace Rule30.Penta
set_option Elab.async false
variable {α : Type} {c : Controller α} {r q s t q' r' : Bool}
  {a b x y u v d e : List α}

theorem Scan.flags (h : Scan c r q a t x) {i : α} (m : i ∈ a) :
    c.wrap i = r ∧ c.last i = false := by
  induction h with
  | nil => contradiction
  | cons f l _ _ ih =>
    rcases List.mem_cons.mp m with rfl|z
    · exact ⟨f,l⟩
    exact ih z

theorem Scan.unique (h : Scan c r q a t x) (k : Scan c r q a s y) :
    t=s ∧ x=y := by
  induction h generalizing s y with
  | nil => cases k; exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih =>
    cases k with
    | cons _ _ _ tail =>
      obtain ⟨e,g⟩ := ih tail
      exact ⟨e,congrArg (List.append _) g⟩

private theorem noOverlap (h : Scan c true q a s x) (k : Scan c false r b t y)
    {i : α} (l : i ∈ a) (m : i ∈ b) : False := by
  have e := (h.flags l).1
  rw [(k.flags m).1] at e
  contradiction

theorem Scan.cut (h : Scan c true q a s x) (k : Scan c false s b q y)
    (h' : Scan c true q d t u) (k' : Scan c false t e q v) (l : a++b=d++e) :
    x=u ∧ y=v := by
  have eq : a=d ∧ b=e := by
    rcases List.append_eq_append_iff.mp l with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
    · cases z with
      | nil => simp
      | cons i z => exact False.elim (noOverlap h' k (i:=i) (by simp) (by simp))
    · cases z with
      | nil => simp
      | cons i z => exact False.elim (noOverlap h k' (i:=i) (by simp) (by simp))
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨rfl,f⟩ := h.unique h'
  exact ⟨f,(k.unique k').2⟩

private theorem noFinal (h : Scan c true q a s x) (k : Scan c false s b q y)
    {i : α} (m : c.last i = true) (l : a++b=u++[i]) : False := by
  have e : i ∈ a++b := by rw [l];simp
  have f : c.last i=false := (List.mem_append.mp e).elim
    (fun v => (h.flags v).2) (fun v => (k.flags v).2)
  rw [m] at f
  contradiction

private theorem lastUnique (h : Legal c) {i : α} (l : c.last i=true)
    (a : c.ok q i=true) (b : c.ok t i=true) : q=t := by
  cases q <;> cases t
  · rfl
  · rw [(h i a b).2.2] at l; contradiction
  · rw [(h i b a).2.2] at l; contradiction
  · rfl

theorem Cycle.congr (h : Legal c) (f : Cycle c a x) (g : Cycle c b y) (l : a=b) :
    x=y := by
  cases f with
  | plain pre post =>
    cases g with
    | plain u v =>
      obtain ⟨rfl,rfl⟩ := Scan.cut pre post u v l
      rfl
    | global _ _ he _ => exact False.elim (noFinal pre post he l)
  | global pre post he hv =>
    cases g with
    | plain u v => exact False.elim (noFinal u v he l.symm)
    | global u v le lv =>
      have m := congrArg List.reverse l
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons.injEq] at m
      cases m.1
      cases lastUnique h he hv lv
      obtain ⟨rfl,rfl⟩ := Scan.cut pre post u v (List.append_cancel_right l)
      rfl

theorem Cycle.unique (h : Legal c) (f : Cycle c a x) (g : Cycle c a y) :
    x=y := Cycle.congr h f g rfl

end Rule30.Penta
