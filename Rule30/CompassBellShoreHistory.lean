import Rule30.CompassBellShoreStream
import Rule30.CompassBellOrbit

/-!
A record at slot n contains the source tape after n ordinary cyclic
tag steps. Keep the records up through the first mark. These are
semantic records. Their addresses are not obtained from a new
physical timing controller.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Plan (Target)
open Pulse (Word)
open CTS (next initial Config)

def state (p : Target) (w : Word) (n : Nat) :=
  iterateSource next (initial p.prog w) n

def command (p : Target) (z : Nat) (w : Word) (n : Nat) : Entry :=
  ⟨p,z,n,(state p w n).tape⟩

def history (p : Target) (z : Nat) (w : Word) (a : Entry) :=
  ∃ n, a=command p z w n ∧ ∀ m<n, ¬(command p z w m).hot

variable (p : Target) (z : Nat) (w : Word)

private theorem succ (f : α → α) (x : α) (n : Nat) :
    iterateSource f x (n+1)=f (iterateSource f x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterateSource,ih,iterateSource]

theorem slot (n : Nat) (nonempty : (state p w n).tape≠[]) :
    (state p w n).phase=Bell.phase p n := by
  induction n with
  | zero =>
    apply Fin.ext
    simp [state,iterateSource,initial,Bell.phase]
  | succ n ih =>
    have e : state p w (n+1)=next (state p w n) := succ ..
    rw [e] at nonempty ⊢
    cases v : (state p w n).tape with
    | nil =>
      have f : next (state p w n)=state p w n := by simp [next,v]
      rw [f,v] at nonempty
      contradiction
    | cons b u =>
      have f := ih (by rw [v];simp)
      apply Fin.ext
      simp [next,v,f,Bell.phase,Nat.mod_add_mod]

theorem mark (n : Nat) :
    (command p z w n).hot ↔ p.marked (state p w n) := by
  change (Bell.phase p n=p.mark ∧ (state p w n).tape.head?=some true) ↔ _
  by_cases e : (state p w n).tape=[]
  · simp [Plan.Target.marked,e]
  rw [Plan.Target.marked,slot p w n e]

theorem bell_gate (n : Nat) :
    (command p z w n).hot ↔
    atTime (input p w) (clock (radius p w) (input p w) n)=true :=
  (mark p z w n).trans (signal p w n).symm

theorem history_iff :
    (∃ a, history p z w a ∧ a.hot) ↔ Halts next p.marked (initial p.prog w) := by
  constructor
  · rintro ⟨a,⟨n,rfl,_⟩,v⟩
    exact ⟨n,(mark p z w n).mp v⟩
  rintro ⟨n,v⟩
  have h := (mark p z w n).mpr v
  clear v
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m<n ∧ (command p z w m).hot
    · obtain ⟨m,le,v⟩ := e
      exact ih m le v
    exact ⟨_,⟨n,rfl,fun m le v => e ⟨m,le,v⟩⟩,h⟩

theorem unique {a b : Entry} (u : history p z w a) (v : history p z w b)
    (f : a.hot) (g : b.hot) : a=b := by
  obtain ⟨i,rfl,h⟩ := u
  obtain ⟨j,rfl,k⟩ := v
  have l : ¬i<j := fun e => k i e f
  have r : ¬j<i := fun e => h j e g
  rw [show i=j by omega]

theorem record_bound (n : Nat) : (n:Int)<(command p z w n).pin := by
  have h : n<unit n :=
    Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n))
      (Nat.pow_le_pow_right (by decide) (by omega : n≤6*n))
  have le : unit n≤(command p z w n).stamp :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos (Port.body p z n (state p w n).tape))
  unfold Entry.pin port age
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
