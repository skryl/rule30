import Rule30.PentaKeelDate

/-! One query per visit. The reader always moves by at most one site
per ordinary tick. Even malformed responses cannot send it east of
its current ray. -/
namespace Rule30.Penta.Keel
open Sail (panel ray)
set_option Elab.async false

def site (u : Nat) := ray (decode u).j + ↑(32*u)
def bit (x : Row) (u : Nat) := run x (32*u) (site u)
def step (p : CTS.Program) (u : Nat) (b : Bool) :=
  if alarm u then u else stamp u (action p (decode u) b)

def walk (p : CTS.Program) (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 => let u := walk p x i; step p u (bit x u)

def state (p : CTS.Program) (x : Row) (i : Nat) := decode (walk p x i)
def sample (p : CTS.Program) (x : Row) (i : Nat) := bit x (walk p x i)
def detects (p : CTS.Program) (x : Row) := ∃ i,alarm (walk p x i)=true

variable (p : CTS.Program) (x : Row)

theorem sane (i : Nat) :
    let c := state p x i
    alarm (walk p x i)=done c ∧
    ∃ n,walk p x i=phase c+2^(c.r+1)*n := by
  induction i with
  | zero =>
    change alarm 0=done start ∧ ∃ n, 0=phase start+2^(start.r+1)*n
    exact ⟨by rw [alarm,width,Nat.log2_zero];decide,0,rfl⟩
  | succ i ih =>
    unfold state at ih ⊢
    rw [walk]
    dsimp only
    rw [step]
    split
    · exact ih
    rw [read]
    exact ⟨leading ..,aligned ..⟩

theorem next {i : Nat} {c : Job} (h : state p x i=c) (l : done c=false) :
    state p x (i+1)=action p c (sample p x i) := by
  have a := (sane p x i).1
  rw [h,l] at a
  unfold state at h ⊢
  rw [walk]
  rw [step,if_neg (by rw [a];decide),read,h]
  rfl

theorem stopped {i : Nat} (h : alarm (walk p x i)=true) :
    walk p x (i+1)=walk p x i := by rw [walk];simp [step,h]

theorem quiet {i n : Nat} (l : i≤n) (d : alarm (walk p x n)=false) :
    alarm (walk p x i)=false := by
  induction n with
  | zero => rwa [show i=0 by omega]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact d
    apply ih (by omega)
    cases a : alarm (walk p x n)
    · rfl
    rw [stopped p x a,a] at d
    contradiction

theorem causal (u : Nat) (b : Bool) (l : alarm u=false) :
    let v := step p u b
    u<v ∧ site u<site v ∧ site v-site u≤↑(32*(v-u)) ∧
      ray (decode u).j - 1 ≤ ray (decode v).j ∧ ray (decode v).j ≤ ray (decode u).j := by
  simp only [step,l,Bool.false_eq_true,if_false,site,read,ray]
  obtain ⟨a,c⟩ := rayMove p (decode u) b
  have := later u (action p (decode u) b)
  omega

theorem where_at (r : Nat) : ray (panel.distance r)=panel.tap r := (panel.geometry r).2.1

theorem ordered {j r : Nat} (h : j≤panel.distance r) :
    panel.tap (r+1)<ray j := by
  have a : panel.tap (r+1)<panel.tap r := panel.decreasing (by omega)
  rw [←where_at,←where_at,ray,ray] at a
  rw [←where_at,ray,ray];omega

theorem distance (r : Nat) : panel.distance r≤panel.distance (r+1) := by
  have h := ordered (r:=r) (Nat.le_refl _)
  rw [←where_at,ray,ray] at h
  omega

variable {s : Nat}
local notation "X" => panel.stream s

theorem value {i : Nat} {c : Job}
    (a : state p X i=c) (l : c.j≤panel.distance c.r) :
    sample p X i=panel.stream (s+phase c) (ray c.j) := by
  obtain ⟨n,h⟩ := (sane p X i).2
  rw [a] at h
  unfold state at a
  rw [sample,bit,site,a,←panel.clock]
  change panel.after X (walk p X i) (ray c.j)=_
  rw [panel.clock,panel.clock,h,←Nat.add_assoc]
  exact panel.periodic _ _ _ _ (ordered l)

end Rule30.Penta.Keel
