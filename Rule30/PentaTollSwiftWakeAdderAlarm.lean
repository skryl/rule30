import Rule30.PentaTollSwiftWakeAdderBoard

/-!
A fixed spatial alarm reports first at T + B + C. At T the actual
cells at sites 1 and 2 already contain the two answer bits. The
alarm uses no clock. On the first marker it tests both cells for
zero. On the next marker it tests a second copy of the sum. The
third marker supplies the remaining case.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
set_option Elab.async false
set_option maxHeartbeats 2300000

def signal (x : Row) :=
  (tag x (-35)=110 ∧ x 1=false ∧ x 2=false) ∨
  (tag x (-35)=73 ∧ x (-2)=false) ∨ tag x (-35)=127

def First (x : Nat → Row) (t : Nat) := (∀ s,s<t → ¬signal (x s)) ∧ signal (x t)

def Answer (x : Nat → Row) (t : Nat) (b c : Bool) :=
  Armed x t ∧ x t 1=(b ^^ c) ∧ x t 2=(b && c) ∧
  x (t+1) (-2)=(!(b ^^ c)) ∧ First x (t+b.toNat+c.toNat)

theorem distinct {x : Nat → Row} {t u : Nat} (p : First x t) (q : First x u) : t=u := by
  rcases Nat.lt_trichotomy t u with h|h|h
  · exact (q.1 t h p.2).elim
  · exact h
  exact (p.1 u h q.2).elim

theorem answer {x : Nat → Row} {t : Nat} (b c : Bool) (m : Armed x t)
    (s : x t 1=(b ^^ c)) (k : x t 2=(b && c)) (d : x (t+1) (-2)=(!(b ^^ c))) :
    Answer x t b c := by
  refine ⟨m,s,k,d,?_⟩
  obtain ⟨w,u,v,r⟩ := m
  have quiet (i : Nat) (l : i<t) : ¬signal (x i) := by
    obtain ⟨g,f,h⟩ := w i l
    simp [signal,g,f,h]
  have z : signal (x t) ↔ b=false ∧ c=false := by
    rw [signal,u,s,k]
    cases b <;> cases c <;> simp
  have o : signal (x (t+1)) ↔ b≠c := by
    simp [signal,v,d]
  have two : signal (x (t+2)) := .inr (.inr r)
  have one (l : b≠c) : First x (t+1) := by
    refine ⟨fun i g => ?_,o.mpr l⟩
    by_cases a : i=t
    · rw [a,z]
      exact fun e => l (e.1.trans e.2.symm)
    exact quiet i (by omega)
  cases b <;> cases c
  · exact ⟨quiet,z.mpr ⟨rfl,rfl⟩⟩
  · exact one (by decide)
  · exact one (by decide)
  refine ⟨fun i l => ?_,two⟩
  change i<t+2 at l
  rcases show i<t ∨ i=t ∨ i=t+1 by omega with a|a|a
  · exact quiet i a
  · rw [a,z];decide
  rw [a,o];decide

def start (n : Nat) := originTime (7+2*n)

theorem margin (n : Nat) : start n+3=date n ∧ date n=offset n+115 ∧ 610<start n-10 := by
  unfold start originTime date offset;omega

theorem driven (n s : Nat) (b c f g : Bool) (l : 610<s) (u : s<start n) :
    Answer (actual n b c (trial s (start n) f g)) (date n) (b ^^ g) (c ^^ f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,r,w⟩ := gate b c f g (7+2*n) s l u
  obtain ⟨p,h,_⟩ := margin n
  apply answer _ _ (armed _ _ _ _)
  · rw [actual,show (1:Int)+↑(date n)-↑(offset n)=116 by omega,←p]
    exact a
  · rw [actual,show (2:Int)+↑(date n)-↑(offset n)=117 by omega,←p]
    exact r
  rw [actual,show (-2:Int)+↑(date n+1:Nat)-↑(offset n)=114 by omega,
    show date n+1=start n+4 by omega]
  exact w

theorem halfAdder (n : Nat) (b c : Bool) : Answer (run (board n b c)) (date n) b c := by
  have a := (margin n).2.2
  have h := driven n (start n-10) b c false false a (by omega)
  rw [original _ _ _ _ rfl rfl,Bool.xor_false,Bool.xor_false] at h
  exact h

theorem time (n : Nat) (b c : Bool) :
    First (run (board n b c)) (763+40*n+b.toNat+c.toNat) :=
  (halfAdder n b c).2.2.2.2

theorem sumControls (n : Nat) (b c : Bool) :
    let x := actual n b c (trial (start n-10) (start n) false true)
    Answer x (date n) (!b) c ∧ ¬First x (date n+b.toNat+c.toNat) := by
  have a := (margin n).2.2
  have h := driven n (start n-10) b c false true a (by omega)
  rw [Bool.xor_true,Bool.xor_false] at h
  refine ⟨h,fun e => ?_⟩
  have d := distinct h.2.2.2.2 e
  cases b <;> simp [Bool.toNat] at d

theorem storedControls (n s : Nat) (b c : Bool) (l : 610<s) (u : s<start n) :
    let x := actual n b c (trial s (start n) true false)
    Answer x (date n) b (!c) ∧ ¬First x (date n+b.toNat+c.toNat) := by
  have h := driven n s b c true false l u
  rw [Bool.xor_false,Bool.xor_true] at h
  refine ⟨h,fun e => ?_⟩
  have d := distinct h.2.2.2.2 e
  cases c <;> simp [Bool.toNat] at d

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
