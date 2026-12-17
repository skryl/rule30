import Rule30.BobbinStationFoldCell

/-!
While scanning the data, the physical flag is the running disjunction.
Each new word starts with the actual previous flag. The phase checks
include all instants between commands.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Stream (wire)
open Array (moment)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

def deck : List Bool → List Op
  | [] => []
  | d::s => cell false d++deck s

def state (b : Bool) (s : List Bool) := b || s.contains true
def active (s : List Bool) (b : Bool) (t : Nat) :=
  ∃ (i : Nat) (lt : i<s.length), moment i≤t ∧
    flag false s[i] (state b (s.take i)) (t-moment i)

variable {x : Row} {s : List Bool} {b d : Bool}

theorem head (s : List Bool) : ∃ o v, o≠Op.keep ∧ program (deck s)=controller o v := by
  cases s with
  | nil => exact ⟨.erase,stripe,by decide,rfl⟩
  | cons d s =>
    exact ⟨.invert,wire [Array.command d,middle false d,.invert,last false] (program (deck s)),
      by decide,rfl⟩

theorem shift (d b : Bool) (s : List Bool) :
    state b (d::s)=state (b || d) s := by
  cases b <;> cases d <;> simp [state]

theorem shifted (s : List Bool) (d b : Bool) (t : Nat) :
    active (d::s) b t ↔ flag false d b t ∨ (1360≤t ∧ active s (b || d) (t-1360)) := by
  constructor
  · rintro ⟨i,l,m,g⟩
    cases i with
    | zero =>
      exact Or.inl (by simpa [state,moment] using g)
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at l
      rw [List.getElem_cons_succ,List.take_succ_cons,shift] at g
      refine Or.inr ⟨by unfold moment at m;omega,i,l,by unfold moment at *;omega,?_⟩
      rw [show t-1360-moment i=t-moment (i+1) by unfold moment;omega]
      exact g
  rintro (e|⟨_,i,l,m,g⟩)
  · exact ⟨0,by simp,Nat.zero_le _,by simpa [state,moment] using e⟩
  refine ⟨i+1,by simp [l],by unfold moment at *;omega,?_⟩
  rw [List.getElem_cons_succ,List.take_succ_cons,shift,
    show t-moment (i+1)=t-1360-moment i by unfold moment;omega]
  exact g

theorem schedule (h : Input x (program (deck s)) b) (t : Nat) :
    detector.fires (run x t) ↔ active s b t := by
  induction s generalizing x t b with
  | nil => exact iff_of_false (closed h t) (by simp [active])
  | cons d s ih =>
    rw [program,deck,Stream.linked] at h
    change Input x (wire (cell false d) (program (deck s))) b at h
    have z := (path h).2.2.2.2.2
    rw [shifted]
    by_cases a : t<1360
    · obtain ⟨o,v,no,e⟩ := head s
      rw [e] at h
      rw [checks h no _ a]
      simp [show ¬1360≤t by omega]
    have u : ¬flag false d b t := by unfold flag;omega
    rw [or_iff_right u,and_iff_right (by omega : 1360≤t)]
    have e := ih z (t-1360)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at e
    exact e

theorem select (u : List Bool)
    (h : Input x (program (deck (u++d::s))) b) :
    Input (run x (moment u.length)) (wire (cell false d) (program (deck s))) (state b u) := by
  induction u generalizing x b with
  | nil =>
    rw [List.nil_append,program,deck,Stream.linked] at h
    simpa [moment,run,state,program] using h
  | cons a u ih =>
    rw [List.cons_append,program,deck,Stream.linked] at h
    rw [List.length_cons,show moment (u.length+1)=1360+moment u.length by unfold moment;omega,
      run_add,shift]
    exact ih (path h).2.2.2.2.2

theorem terminates (h : Input x (program (deck s)) b) :
    Input (run x (moment s.length)) stop (state b s) := by
  induction s generalizing x b with
  | nil => simpa [moment,run,state,program,deck] using h
  | cons d s ih =>
    rw [program,deck,Stream.linked] at h
    rw [List.length_cons,show moment (s.length+1)=1360+moment s.length by unfold moment;omega,
      run_add,shift]
    exact ih (path h).2.2.2.2.2

end Rule30.Quad.Command.BobbinStation.Bank.Fold
