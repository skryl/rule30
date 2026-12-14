import Rule30.CompassStore

/-!
Every finite or infinite command sequence has a single initial
preparation. The same tape works for every initial right word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Motion (Tape)
open FastReturn (Agree)
open Ruler

abbrev Program := Nat → Command

def build (p : Program) (u : Tape) (i : Nat) : Nat → Tape
  | 0 => u
  | n+1 => (p i).load (build p u (i+1) n)

def tape (p : Program) (i d : Nat) :=
  build p Schedule.bare i (d+1) d

def start (u : Tape) (w : Nat) : Row := fun j =>
  if j<0 then u (-1-j).toNat else input w j

def history (p : Program) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => (p k).next (history p s k)

def answer (p : Program) (s i : Nat) := (p i).value (history p s i)

variable {p q : Program} {u v : Tape} {i n m w : Nat}

theorem build_same (le : n≤m) (h : ∀ j, j<n → p (i+j)=q (i+j)) :
    Agree (build p u i n) (build q v i m) (2634*n) := by
  induction n generalizing m i with
  | zero => intro _ hi;omega
  | succ n ih =>
    match m with
    | 0 => omega
    | m+1 =>
      rw [build,build,show p i=q i from h 0 (by omega),Nat.mul_succ]
      apply load_same
      apply ih (by omega)
      intro j hj
      rw [Nat.add_assoc]
      exact h _ (by omega)

theorem tape_same (p : Program) (u : Tape) (i n : Nat) :
    Agree (build p u i n) (tape p i) (2634*n) := by
  intro d hd
  rw [tape]
  by_cases lo : n≤d+1
  · exact build_same lo (fun _ _ => rfl) _ hd
  exact (build_same (p:=p) (q:=p) (u:=Schedule.bare) (v:=u) (i:=i)
    (show d+1≤n by omega) (fun _ _ => rfl) d (by omega)).symm

theorem fixed (p : Program) (i : Nat) :
    tape p i=(p i).load (tape p (i+1)) := by
  funext d
  unfold tape
  rw [build]
  exact load_same (p i) (tape_same p Schedule.bare (i+1) d) _ (by omega)

theorem start_ready (u : Tape) (w : Nat) :
    Ready 1 u (start u w) := by
  refine ⟨(input_ok w).1.copy (fun _ hi => if_neg (by omega)),fun j => ?_⟩
  rw [start,if_pos (by omega),show (-1-(-1-(j:Int))).toNat=j by omega]

theorem start_pack (u : Tape) (w : Nat) :
    Packed (start u w) 0 (startWord w) := by
  intro i
  rw [start,if_neg (by omega),input_pack]

theorem epoch_next (x : Row) (n : Nat) :
    epoch x (n+1)=run (epoch x n) 2634 := by
  rw [epoch,Nat.mul_succ,run_add,epoch]

theorem runFinite (p : Program) (u : Tape) (n w : Nat) (i : Nat) (le : i≤n) :
    let x := start (build p u 0 n) w
    Ready 1 (build p u i (n-i)) (epoch x i) ∧
    Packed (epoch x i) 0 (history p (startWord w) i) := by
  let x := start (build p u 0 n) w
  induction i with
  | zero => exact ⟨start_ready _ _,start_pack _ _⟩
  | succ i ih =>
    obtain ⟨a,r⟩ := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,build] at a
    have e : Active (p i) (contact false (build p u (i+1) (n-(i+1)))) (epoch x i) := a
    dsimp only
    rw [epoch_next,history]
    exact ⟨e.reset,e.next r⟩

theorem runForever (p : Program) (w i : Nat) :
    let x := start (tape p 0) w
    Ready 1 (tape p i) (epoch x i) ∧
    Packed (epoch x i) 0 (history p (startWord w) i) := by
  let x := start (tape p 0) w
  induction i with
  | zero => exact ⟨start_ready _ _,start_pack _ _⟩
  | succ i ih =>
    obtain ⟨a,r⟩ := ih
    rw [fixed _ i] at a
    have e : Active (p i) (contact false (tape p (i+1))) (epoch x i) := a
    dsimp only
    rw [epoch_next,history]
    exact ⟨e.reset,e.next r⟩

def At (p : Program) (w i : Nat) (x : Row) :=
  (∃ u, Active (p i) (contact false u) (epoch x i)) ∧
  Packed (epoch x i) 0 (history p (startWord w) i)

theorem finite (p : Program) (u : Tape) (w : Nat) (lt : i<n) :
    At p w i (start (build p u 0 n) w) := by
  obtain ⟨a,r⟩ := runFinite p u n w i (by omega)
  rw [show n-i=n-(i+1)+1 by omega,build] at a
  exact ⟨⟨_,a⟩,r⟩

theorem infinite (p : Program) (w i : Nat) : At p w i (start (tape p 0) w) := by
  obtain ⟨a,r⟩ := runForever p w i
  rw [fixed _ i] at a
  exact ⟨⟨_,a⟩,r⟩

variable {x : Row}

theorem At.observe (h : At p w i x) :
    let t := 2634*i
    let o := p i
    let b := answer p (startWord w) i
    run x t (-656)=(!o.replace) ∧ run x t (-657)=(!o.datum) ∧
    run x (t+952) 295=(!o.datum) ∧ run x (t+952) 296=o.replace ∧
    run x (t+952) 297=(!signal (epoch x i)) ∧
    run x (t+953) 296=b ∧ run x (t+1791) 150=(!b) := by
  obtain ⟨⟨u,a⟩,r⟩ := h
  obtain ⟨d,e,z,_⟩ := a.table
  have m := a.record.1.zero
  rw [shift,a.sampled r] at m
  have k : decide (((p i).result (bitAt (history p (startWord w) i))).toNat=0)=
      (!answer p (startWord w) i) := by
    unfold answer Command.value
    cases (p i).result (bitAt (history p (startWord w) i)) <;> decide
  rw [k] at m
  dsimp only
  rw [run_add,run_add _ (2634*i) 953,run_add _ (2634*i) 1791]
  exact ⟨a.raw.1,a.raw.2,d,e,z,a.saved r,m⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
