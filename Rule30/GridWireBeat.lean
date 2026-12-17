import Rule30.GridWireFresh

/-!
One high in every seven cells gives a cycle of four rows. Site 1
alternates every tick. Its eastern neighbor selects one, one, two,
two as the delays between the same site's read and subsequent write.
Every payload bit occupies one cell immediately west of this circuit.
-/
namespace Rule30.Grid.Wire.Beat

def bit (t j : Nat) : Bool :=
  match t with
  | 0 => decide (j=0)
  | 1 => decide (j=0 ∨ j=1 ∨ j=6)
  | 2 => decide (j=2 ∨ j=5 ∨ j=6)
  | _ => decide (j≠6)

def clock (t : Nat) : Row := fun i => bit (t%4) (i%7).toNat
def load (w : Digits) : Row := fun i =>
  if i≤0 then clock 0 i ^^ w (-i).toNat else clock 0 i
def double (x : Row) (t : Nat) := run x t 1=run x (t+1) 1
def bright (x : Row) (t : Nat) := run x t 4=true ∧ run x t 6=true

theorem tick (t : Nat) : step (clock t)=clock (t+1) := by
  have f : ∀ u : Fin 4,∀ j : Fin 7,
      localRule (bit u.val ((j.val+6)%7)) (bit u.val j.val) (bit u.val ((j.val+1)%7))=
        bit ((u.val+1)%4) j.val := by decide
  funext i
  have q := f ⟨t%4,by omega⟩ ⟨(i%7).toNat,by omega⟩
  change localRule (bit (t%4) ((i-1)%7).toNat) (bit (t%4) (i%7).toNat)
    (bit (t%4) ((i+1)%7).toNat)=bit ((t+1)%4) (i%7).toNat
  rw [show ((i-1)%7).toNat=((i%7).toNat+6)%7 by omega,
    show ((i+1)%7).toNat=((i%7).toNat+1)%7 by omega,
    show (t+1)%4=(t%4+1)%4 by omega]
  exact q

theorem runs (t : Nat) : run (clock 0) t=clock t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,tick]

theorem cycle (t : Nat) :
    clock t 1=decide (t%2=1) ∧
      Head.lag (clock t) 1=(if t%4<2 then 1 else 2) ∧
      (clock t 4=true ↔ t%4=3) ∧
      (clock t 5=true ↔ 2≤t%4) ∧
      (clock t 6=true ↔ t%4=1 ∨ t%4=2) := by
  have f : ∀ u : Fin 4,
      bit u.val 1=decide (u.val%2=1) ∧
      (if bit u.val 2 then (2:Nat) else 1)=(if u.val<2 then 1 else 2) ∧
      (bit u.val 4=true ↔ u.val=3) ∧
      (bit u.val 5=true ↔ 2≤u.val) ∧
      (bit u.val 6=true ↔ u.val=1 ∨ u.val=2) := by decide
  have v := f ⟨t%4,by omega⟩
  dsimp only at v
  rw [show t%4%2=t%2 by omega] at v
  exact v

theorem opposite (t : Nat) : clock t 1≠clock (t+1) 1 := by
  rw [(cycle t).1,(cycle _).1]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem dark (t : Nat) : ¬(clock t 4=true ∧ clock t 6=true) := by
  rw [(cycle t).2.2.1,(cycle t).2.2.2.2]
  omega

theorem empty {w : Digits} (h : ¬∃ k,w k=true) : load w=clock 0 := by
  funext i
  have p (k : Nat) : w k=false := by
    cases e : w k
    · rfl
    exact False.elim (h ⟨k,e⟩)
  simp [load,p]

theorem literal (w : Digits) (k : Nat) : load w (-↑k)=(clock 0 (-↑k) ^^ w k) := by
  rw [load,if_pos (by omega),show (- -↑k:Int).toNat=k by omega]

theorem first_digit {w : Digits} (h : ∃ k,w k=true) : ∃ k,source w 0 k := by
  obtain ⟨k,g⟩ := h
  rcases scan w 0 (k+1) with q | ⟨i,_,u⟩
  · have d := q k (by omega)
    rw [Nat.zero_add,g] at d
    contradiction
  exact ⟨i,u⟩

theorem head {w : Digits} {k : Nat} (h : source w 0 k) :
    Rightmost (load w) (clock 0) (-↑k) := by
  constructor
  · have p := h.2
    rw [Nat.zero_add] at p
    rw [literal,p]
    simp
  intro i l
  rw [load]
  split
  · have g := h.1 (-i).toNat (by omega)
    rw [Nat.zero_add] at g
    rw [g,Bool.xor_false]
  rfl

theorem first_double {w : Digits} {k : Nat} (h : source w 0 k) :
    double (load w) k ∧ ∀ t<k,¬double (load w) t := by
  have p (t : Nat) : Rightmost (run (load w) t) (clock t) (-↑k+↑t) := by
    rw [←runs]
    exact (head h).after t
  constructor
  · rw [double,(p k).2 _ (by omega)]
    have d := (p (k+1)).1
    rw [show -↑k+↑(k+1:Nat)=(1:Int) by omega] at d
    exact (show ∀ a b c : Bool,b≠c → a≠c → a=b by decide) _ _ _ d (opposite k)
  intro t l
  rw [double,(p t).2 _ (by omega),(p (t+1)).2 _ (by omega)]
  exact opposite t

/-- A single fixed column with two consecutive equal samples. -/
theorem detects (w : Digits) : (∃ t,double (load w) t) ↔ ∃ k,w k=true := by
  constructor
  · rintro ⟨t,f⟩
    by_cases g : ∃ k,w k=true
    · exact g
    rw [double,empty g,runs,runs] at f
    exact False.elim (opposite t f)
  intro h
  obtain ⟨k,g⟩ := first_digit h
  exact ⟨k,(first_double g).1⟩

end Rule30.Grid.Wire.Beat
