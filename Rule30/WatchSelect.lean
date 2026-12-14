import Rule30.WatchContinue

/-!
The pass count is the entire program. Nothing in the starting
word depends on the requested gate. When the finite control ends,
the right suffix alone decides whether the alarm ever fires.
-/
namespace Rule30.Watched.Control.Select

open Gates (Op result)

def load (a b : Bool) := 0x220ab6 ||| (a.toNat <<< 13) ||| (b.toNat <<< 52)

def count (g : Op) : Nat :=
  match g.val with
  | 0 => 5
  | 1 => 11
  | 2 => 37
  | 3 => 55
  | 4 => 21
  | 5 => 25
  | 6 => 43
  | 7 => 31
  | 8 => 27
  | 9 => 75
  | 10 => 39
  | 11 => 19
  | 12 => 15
  | 13 => 83
  | 14 => 23
  | _ => 13

def witness (g : Op) (a b : Bool) : Nat :=
  let r : Nat × Nat × Nat × Nat :=
    match g.val with
    | 0 => (90, 90, 90, 90)
    | 1 => (76, 90, 100, 90)
    | 2 => (60, 100, 110, 60)
    | 3 => (76, 160, 150, 60)
    | 4 => (90, 60, 120, 90)
    | 5 => (250, 130, 306, 220)
    | 6 => (40, 100, 186, 50)
    | 7 => (270, 46, 100, 80)
    | 8 => (90, 40, 50, 76)
    | 9 => (60, 130, 90, 210)
    | 10 => (100, 76, 50, 76)
    | 11 => (166, 60, 40, 130)
    | 12 => (140, 160, 190, 126)
    | 13 => (60, 60, 46, 76)
    | 14 => (150, 606, 76, 166)
    | _ => (136, 106, 256, 196)
  if b then if a then r.2.2.2 else r.2.2.1
  else if a then r.2.1 else r.1

def raw (g : Op) (a b : Bool) := word (load a b) (count g) <<< 1

private def valid (x t : Nat) (r : Bool) :=
  let n := t/10
  let y := after x n
  allows n x &&
    (if r then
       if t%10=0 then y.testBit 0
       else t%10==6 && !y.testBit 0 && (act 5 y).testBit 0
     else decide (y%8192∈A))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
private theorem table : ∀ g : Op, ∀ a b : Bool,
    valid (raw g a b) (witness g a b) (result g a b)=true := by decide +kernel

private theorem sizes : ∀ g : Op, ∀ a b : Bool,
    5≤count g ∧ count g≤83 ∧ witness g a b≤606 := by decide +kernel

private theorem transport (n x y : Nat) (h : Match x y (13+10*n)) :
    allows n x=allows n y ∧ Match (after x n) (after y n) 13 := by
  induction n generalizing x y with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    have p := act_match 5 (h.restrict (show 13+10*n+3+1+5+1≤13+10*(n+1) by omega))
    obtain ⟨e,r⟩ := ih (hop x) (hop y) (act_match 3 p)
    refine ⟨?_,r⟩
    rw [allows,allows,h 0 (by omega),p 0 (by omega),e]

private theorem same {x y t : Nat} (h : Match x y (13+10*(t/10))) (r : Bool) :
    valid x t r=valid y t r := by
  obtain ⟨e,m⟩ := transport _ _ _ h
  have p := act_match 5 (m.restrict (show 1+5+1≤13 by decide))
  simp only [valid,e,m 0 (by decide),p 0 (by decide),show 8192=2^13 by decide,m.clip]

private theorem checked {x t : Nat} {r : Bool} (h : valid x t r=true) :
    if r then First (launch [] x) t else ¬ alarm.eventually (launch [] x) := by
  simp only [valid,Bool.and_eq_true] at h
  cases r with
  | false => exact stable _ _ h.1 (by unfold Stable;exact of_decide_eq_true h.2)
  | true =>
    have p := h.2
    by_cases b : t%10=0
    · simp only [b,if_true] at p
      exact (show 10*(t/10)=t by omega) ▸ reports _ _ h.1 p
    simp only [b,if_true,if_false,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at p
    exact (show 10*(t/10)+6=t by omega) ▸ reports_later _ _ h.1 p.1.2 p.2

def present (w : Nat) (a b : Bool) := w%2^1024=load a b

private theorem init (a b : Bool) :
    quietFor (load a b) 3=true ∧ Locked (word (load a b) 3) ∧
    (load a b).testBit 13=a ∧ (load a b).testBit 52=b := by
  cases a <;> cases b <;> unfold Locked <;> decide +kernel

theorem active (a b : Bool) (n : Nat) : live (load a b) n := by
  obtain ⟨p,q,_⟩ := init a b
  intro i hi
  by_cases lt : i<3
  · exact (checks _ _).mp p _ lt
  have shift : word (load a b) i=word (word (load a b) 3) (i-3) := by
    rw [show i=3+(i-3) by omega,show 3+(i-3)-3=i-3 by omega,Nat.add_comm]
    rfl
  rw [shift]
  exact (q.forever _).stable.2.1

def code (g : Op) := hold (count g) []

theorem sites (g : Op) (a b : Bool) : input (code g) (load a b) 15=a ∧
    input (code g) (load a b) 54=b :=
  ⟨(operand _ _ 13).trans (init a b).2.2.1,(operand _ _ 52).trans (init a b).2.2.2⟩

theorem evaluate {w : Nat} {a b : Bool} (h : present w a b) (g : Op) :
    if result g a b then First (input (code g) w) (4*count g+witness g a b)
    else ¬ alarm.eventually (input (code g) w) := by
  have m : Match (load a b) w 1024 := (Match.same h).symm
  obtain ⟨_,u,v⟩ := sizes g a b
  have p := loop [] (m.live (count g) (by omega) (active _ _ _))
  have z : Match (raw g a b) (word w (count g) <<< 1) (13+10*(witness g a b/10)) := by
    have c := (m.restrict (show 640+4*count g≤1024 by omega)).later (count g)
    intro i hi
    rw [raw,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,c (i-1) (by omega)]
  have r := table g a b
  rw [same z] at r
  have f := checked r
  cases e : result g a b <;> rw [e] at f
  · exact mt p.eventual.mp f
  exact p.completes f

theorem literal (g : Op) (a b : Bool) :
    alarm.eventually (input (code g) (load a b)) ↔ result g a b=true := by
  have s : present (load a b) a b := by unfold present;cases a <;> cases b <;> decide +kernel
  have h := evaluate s g
  cases e : result g a b <;> rw [e] at h
  · exact ⟨fun k => False.elim (h k),fun k => by cases k⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,h.1⟩⟩

end Rule30.Watched.Control.Select
