import Rule30.QuickIslandsLayout

/-! Exact continuous alarm semantics at the separated locations. -/
namespace Rule30.Quick.Islands

def date (i : Nat) := 240*slot i+77

theorem days (i : Nat) : date i+4<date (i+1) := by
  have := greater i
  unfold date
  omega

theorem grows_date (i j : Nat) (l : i≤j) : date i+4*(j-i)≤date j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];omega
    have := days j
    have := ih (by omega)
    omega

theorem injective {i j : Nat} (h : date i=date j) : i=j := by
  rcases Nat.le_total i j with l|l
  · have := grows_date i j l;omega
  · have := grows_date j i l;omega

theorem delay (P : Plan) (v : Bool) (i j : Nat) (a : slot i<j) (b : j≤slot (i+1)) :
    reg (spread P) v j=reg (spread P) v (slot i+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : slot i=j
    · rw [h]
    rw [reg,between _ i _ (by omega) (by omega),Op.next,ih (by omega) (by omega)]
    simp [blank]

theorem stretch (P : Plan) (v : Bool) (i : Nat) :
    reg (spread P) v (slot i)=reg P v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [delay P v i _ (greater i) (Nat.le_refl _),reg,live,ih,reg]

theorem register (P : Plan) (i : Nat) :
    run (board P) (240*slot i) 7=reg P false i ∧
    run (board P) (240*slot i) 9=reg P false i ∧
    run (board P) (240*slot i+60) 7=(reg P false i ^^ (P i).first) := by
  have a := heads (placed (spread P) false) (slot i)
  rw [stretch,live] at a
  exact a

theorem continuous (P : Plan) (t : Nat) : watch.fires (run (board P) t) ↔
    ∃ i,(P i).report (reg P false i)=true ∧ t=date i := by
  rw [board,report]
  constructor
  · rintro ⟨k,h,g⟩
    by_cases e : slot (cursor k)=k
    · have b := h
      rw [←e,live,stretch] at b
      exact ⟨cursor k,b,by rw [g,date,e]⟩
    simp [spread,e,blank,Op.report] at h
  rintro ⟨i,h,g⟩
  exact ⟨slot i,by rwa [live,stretch],g⟩

theorem when (P : Plan) (i : Nat) : watch.fires (run (board P) (date i)) ↔
    (P i).report (reg P false i)=true := by
  rw [continuous]
  constructor
  · rintro ⟨j,h,e⟩;rwa [injective e]
  exact fun h => ⟨i,h,rfl⟩

@[simp] theorem toggle_next (a v : Bool) : (toggle a).next v=(v ^^ a) := by
  simp [Op.next,toggle]

@[simp] theorem inspect_next (a v : Bool) : (inspect a).next v=v := by
  cases a <;> cases v <;> rfl

@[simp] theorem blank_next (v : Bool) : blank.next v=v := by simp [Op.next,blank]

@[simp] theorem toggle_report (a v : Bool) : (toggle a).report v=false := rfl

@[simp] theorem inspect_report (a v : Bool) : (inspect a).report v=(a && v) := by
  cases a <;> cases v <;> rfl

@[simp] theorem blank_report (v : Bool) : blank.report v=false := rfl

end Rule30.Quick.Islands
