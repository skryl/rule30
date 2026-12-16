import Rule30.DoubleRelayBobbinDiagonalCore

/-! No ordinary finite two-counter machine can recognize the complement
of the fixed interpreter's halting set by halting. A total decider with
an answer given by the final label and a zero test is impossible too.
Every input in these statements is an ordinary natural in X with Y zero. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two
set_option Elab.async false
variable {m : Nat} (d : Fin m → Instr (Fin m)) (e : Fin m)

theorem own :
    ∃ n, target n ↔ Run d ⟨e,n,0⟩ := by
  let f : Exit m := fun _ => .halt
  let n := request d e f
  have r (i : Fin m) : body d e f (.ask i)=replace .ask .halt (d i) := rfl
  exact ⟨n,(diagonal d e f).trans (embeddedCopy r ⟨e,n,0⟩)⟩

theorem noComplement : ¬ ∀ n, Run d ⟨e,n,0⟩ ↔ ¬target n := by
  intro h
  obtain ⟨n,g⟩ := own d e
  have a := g.trans (h n)
  have b : ¬target n := fun l => (a.mp l) l
  exact b (a.mpr b)

abbrev Answer (m : Nat) := Fin m → Bool → Bool

def result (a : Answer m) (s : Config (Fin m)) : Bool :=
  a s.pc (decide (s.x=0))

def Decides (a : Answer m) (goal : Nat → Prop) : Prop :=
  ∀ n, ∃ k,
    let u := iterateSource (Two.step d) ⟨e,n,0⟩ k
    stopped d u ∧ (result a u=true ↔ goal n)

def route (b : Bool) : Site m := if b then .loop else .quit

def invert (a : Answer m) : Exit m := fun i =>
  .decX (route (a i false)) (route (a i true))

theorem verdict (f : Exit m) (b : Bool) (x y : Nat) :
    Run (body d e f) ⟨route b,x,y⟩ ↔ ¬ b=true := by
  cases b with
  | false => exact ⟨fun _ => by decide,fun _ => ⟨0,rfl⟩⟩
  | true =>
    constructor
    · rintro ⟨n,h⟩
      induction n generalizing x with
      | zero => contradiction
      | succ n ih => exact ih (x+1) h
    exact fun h => False.elim (h rfl)

theorem inverted (a : Answer m) (s : Config (Fin m)) (h : stopped d s) :
    Run (body d e (invert a)) (embed .ask s) ↔ ¬result a s=true := by
  obtain ⟨q,x,y⟩ := s
  change d q=.halt at h
  rw [forward]
  simp only [embed,Two.step,body,h,replace,invert,result]
  cases x with
  | zero => exact verdict d e _ (a q true) 0 y
  | succ x => exact verdict d e _ (a q false) x y

theorem noDecider (a : Answer m) : ¬ Decides d e a target := by
  intro h
  let f := invert a
  let n := request d e f
  obtain ⟨k,g,z⟩ := h n
  have r (i : Fin m) : body d e f (.ask i)=replace .ask (f i) (d i) := rfl
  have u := (diagonal d e f).trans
    ((embeddedUntil r ⟨e,n,0⟩ k g).trans (inverted d e a _ g))
  rw [z] at u
  have b : ¬target n := fun l => (u.mp l) l
  exact b (u.mpr b)

theorem transfer (a : Answer m) (goal : Nat → Prop) (t : ∀ n,goal n ↔ target n) :
    (¬ ∀ n, Run d ⟨e,n,0⟩ ↔ ¬ goal n) ∧ ¬ Decides d e a goal := by
  constructor
  · intro h
    exact noComplement d e (fun n => (h n).trans (not_congr (t n)))
  intro h
  apply noDecider d e a
  intro n
  obtain ⟨k,g,r⟩ := h n
  exact ⟨k,g,r.trans (t n)⟩

end Rule30.DoubleRelay.Bobbin.Diagonal
