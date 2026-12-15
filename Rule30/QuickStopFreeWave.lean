import Rule30.QuickStopFreeWaveCut

/-! Three or more consecutive misses before the first
issue force its operand to be exactly 39 or 125. Site 20
then distinguishes the two four ticks after the warning. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Wave

def value (x : Row) (k : Nat) := operand (run x (11*k))
def bit (x : Row) (k : Nat) := run x (11*k+9) 20
def forecast (x : Row) (k : Nat) := 11*k+(if bit x k then 54 else 76)

variable {x : Row} {k : Nat}

theorem second (a : Primed x) (p : First (issued x) k) (l : 2≤k) :
    (value x k=7 ∨ value x k=29 ∨ value x k=39 ∨ value x k=45 ∨
      value x k=93 ∨ value x k=125) ∧
    ∃ d,(d=54 ∨ d=76) ∧ Ten.Break (Ten.trace x k) (11*k+d) := by
  obtain ⟨i,u⟩ := reached a p.2 (by decide : 0<2) (by decide) l
  have w := (route ⟨22,by decide⟩ i).1
  have h : value x k=sample ((layer 22).get i.val) := u.read w
  have q : Ten.quick (run x (11*k))=true := by
    have g := launch p
    have v := (later a p.2 (by omega)).2
    change decide (choice x k=2)=true
    split at v <;> exact decide_eq_true (by omega)
  have r : choose (sample ((layer 22).get i.val))≠0 := by rw [←h];exact launch p
  obtain ⟨m,b⟩ := two i r
  have y := revised b u (by decide)
  obtain ⟨v,g,o⟩ := range (a.visit p.2) y (by decide) q
  rw [h]
  exact ⟨m,_,by omega,Ten.receipt a p.2 (by omega) o⟩

theorem classify (a : Primed x) (p : ∀ j<k,issued x j=false) (l : 3≤k) :
    (cold (value x k)=true ∧ choice x k=0) ∨
    ((value x k=39 ∨ value x k=125) ∧ choice x k=2 ∧
      bit x k=decide (value x k=125) ∧
      Ten.Break (Ten.trace x k) (forecast x k)) := by
  obtain ⟨i,u⟩ := reached a p (by decide : 0<3) (by decide) l
  have w := (route ⟨33,by decide⟩ i).1
  have h : value x k=sample ((layer 33).get i.val) := u.read w
  have e : choice x k=choose (sample ((layer 33).get i.val)) := congrArg choose h
  rcases three i with ⟨c,d⟩|⟨j,d,b,r⟩
  · exact Or.inl ⟨by rw [h];exact c,e.trans d⟩
  have g : sample ((layer 33).get i.val)=39 ∨ sample ((layer 33).get i.val)=125 :=
    of_decide_eq_true j
  have m := a.visit p
  have v : bit x k=decide (value x k=125) := by
    rw [bit,run_add,h]
    exact read m (original b u g) g
  refine Or.inr ⟨by rw [h];exact g,e.trans d,v,?_⟩
  have c : offset (sample ((layer 33).get i.val))=44 ∨
      offset (sample ((layer 33).get i.val))=66 := by unfold offset;split <;> omega
  have q : Ten.quick (run x (11*k))=true := decide_eq_true (e.trans d)
  obtain ⟨z,f,o⟩ := range m (revised r u (by omega)) (by omega) q
  have y := Ten.receipt a p (by omega) o
  have s : forecast x k=11*k+(z+10) := by
    rw [forecast,v,h]
    unfold offset at f
    rcases g with g|g <;> rw [g] at f ⊢ <;> simp at f ⊢ <;> omega
  rw [s]
  exact y

theorem report (a : Primed x) (p : First (issued x) k) (l : 3≤k) :
    First (Lead.signal x) (11*k+5) ∧ Loss x (11*k+32) ∧
    ((value x k=39 ∧ bit x k=false ∧ Ten.Break (Ten.trace x k) (11*k+76)) ∨
     (value x k=125 ∧ bit x k=true ∧ Ten.Break (Ten.trace x k) (11*k+54))) := by
  rcases classify a p.2 l with h|⟨w,h,b,c⟩
  · exact False.elim ((launch p) h.2)
  have y := (Lead.word a p).1
  rw [Lead.date,h,show Lead.endAt 2=5 by decide] at y
  refine ⟨y,loss a p (by rw [arrival,h];omega),?_⟩
  rw [forecast,b] at c
  rcases w with e|e
  · rw [e] at b c
    exact Or.inl ⟨e,b,c⟩
  rw [e] at b c
  exact Or.inr ⟨e,b,c⟩

end Rule30.Quick.Stop.Free.Port.Map.Wave
