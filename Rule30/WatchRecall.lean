import Rule30.WatchHistory

/-!
Run two NAND commands, clear the accumulator, and issue a sequence
of regular passes. The count selects any Boolean gate on the two
earlier inputs. At the end of the clear the entire left portion
through site 36 has forgotten both inputs. Later distinctions must
therefore come from the newly written high part of the right word.
-/
namespace Rule30.Watched.Control.Store.Recall

open Gates (Op result)

def initialWord := 0x7735
def ops (a b : Bool) : List Instruction := [.nand a,.nand b,.clear]
def archive (a b : Bool) := memory (ops a b) initialWord

def count (g : Op) : Nat :=
  match g.val with
  | 0 => 173
  | 1 => 373
  | 2 => 217
  | 3 => 107
  | 4 => 183
  | 5 => 71
  | 6 => 165
  | 7 => 145
  | 8 => 55
  | 9 => 293
  | 10 => 325
  | 11 => 229
  | 12 => 125
  | 13 => 247
  | 14 => 297
  | _ => 233

def witness (g : Op) (a b : Bool) : Nat :=
  let r : Nat × Nat × Nat × Nat :=
    match g.val with
    | 0 => (60, 90, 60, 60)
    | 1 => (46, 40, 120, 60)
    | 2 => (50, 490, 70, 40)
    | 3 => (46, 160, 60, 50)
    | 4 => (40, 60, 90, 200)
    | 5 => (46, 50, 46, 50)
    | 6 => (190, 136, 46, 70)
    | 7 => (106, 50, 76, 50)
    | 8 => (140, 50, 160, 106)
    | 9 => (60, 220, 90, 46)
    | 10 => (40, 76, 60, 46)
    | 11 => (106, 76, 90, 176)
    | 12 => (40, 120, 100, 46)
    | 13 => (76, 40, 50, 46)
    | 14 => (40, 46, 186, 200)
    | _ => (46, 150, 136, 86)
  if b then if a then r.2.2.2 else r.2.2.1
  else if a then r.2.1 else r.1

def scan (g : Op) := hold (count g) []
def seed (g : Op) (a b : Bool) := input (train (ops a b) (scan g)) initialWord

theorem ready : Held initialWord true := by
  constructor
  · unfold Locked
    decide +kernel
  decide +kernel

theorem saved (cs : List Nat) (a b : Bool) :
    Held (archive a b) false ∧
    Gap (input (train (ops a b) cs) initialWord) 300 (input cs (archive a b)) :=
  continuation _ _ ready (by simp [ops,runs,exit])

def raw (g : Op) (a b : Bool) := word (archive a b) (count g) <<< 1

def cert (x t : Nat) (r : Bool) :=
  let n := t/10
  let y := after x n
  allows n x &&
    (if r then
       if t%10=0 then y.testBit 0
       else t%10==6 && !y.testBit 0 && (act 5 y).testBit 0
     else decide (y%8192∈A))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem table : ∀ g : Op, ∀ a b : Bool,
    cert (raw g a b) (witness g a b) (result g a b)=true := by decide +kernel

theorem checked {x t : Nat} {r : Bool} (h : cert x t r=true) :
    if r then First (launch [] x) t else ¬ alarm.eventually (launch [] x) := by
  simp only [cert,Bool.and_eq_true] at h
  cases r with
  | false => exact stable _ _ h.1 (by unfold Stable;exact of_decide_eq_true h.2)
  | true =>
    have p := h.2
    by_cases b : t%10=0
    · simp only [b,if_true] at p
      exact (show 10*(t/10)=t by omega) ▸ reports _ _ h.1 p
    simp only [b,if_true,if_false,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at p
    exact (show 10*(t/10)+6=t by omega) ▸ reports_later _ _ h.1 p.1.2 p.2

theorem finish (g : Op) (a b : Bool) :
    if result g a b then First (seed g a b) (300+4*count g+witness g a b)
    else ¬ alarm.eventually (seed g a b) := by
  obtain ⟨p,r⟩ := saved (scan g) a b
  have q := r.trans (loop [] (p.lock.live (count g)))
  have e := checked (table g a b)
  cases h : result g a b <;> rw [h] at e
  · exact mt q.eventual.mp e
  exact q.completes e

theorem evaluate (g : Op) (a b : Bool) :
    alarm.eventually (seed g a b) ↔ result g a b=true := by
  have h := finish g a b
  cases e : result g a b <;> rw [e] at h
  · exact ⟨fun k => False.elim (h k),fun k => by cases k⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,h.1⟩⟩

theorem revisited (g : Op) (a b : Bool) :
    run (seed g a b) 300=input (scan g) (archive a b) := (saved _ _ _).2.eq

theorem cleared (g : Op) (a b c d : Bool) (i : Int) (h : i≤36) :
    run (seed g a b) 300 i=run (seed g c d) 300 i := by
  rw [revisited,revisited]
  by_cases hi : 2≤i
  · have p : ∀ u v : Bool, archive u v%2^35=0x555555552 := by decide +kernel
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
    rw [operand,operand,Match.same (n:=35) (p a b) j (by omega),
      Match.same (n:=35) (p c d) j (by omega)]
  by_cases u : i=1
  · rw [u,input,input,launch,launch,edge,edge];simp [Nat.testBit_shiftLeft]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [input,input,launch,launch,left,left]

theorem blank (g : Op) (a b : Bool) (i : Int) (h : 17≤i) :
    seed g a b i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
  rw [seed,operand]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : initialWord<2^15)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem station (g : Op) (a b : Bool) :
    let s := seed g a b
    s (-5)=a ∧ s 2=true ∧
    run s 100 (-5)=b ∧ run s 100 2=(!a) ∧
    run s 200 2=(!(!a && b)) ∧ run s 300 2=false := by
  dsimp only
  let tail1 := train [.nand b,.clear] (scan g)
  let tail2 := train [.clear] (scan g)
  obtain ⟨p,q⟩ := apply_instruction (.nand a) tail1 ready rfl
  obtain ⟨r,t⟩ := apply_instruction (.nand b) tail2 p rfl
  have x : seed g a b=input (packet (.nand a)++tail1) initialWord := by
    rw [seed,ops,step_train]
  have u : run (seed g a b) 100=input (packet (.nand b)++tail2) (update (.nand a) initialWord) := by
    rw [x,q.eq]
    simp only [tail1,step_train,tail2]
  refine ⟨by rw [x,data],stored _ ready,by rw [u,data],?_,?_,?_⟩
  · rw [u,stored _ p]
    simp [write]
  · rw [show 200=100+100 by decide,run_add,u,t.eq,stored _ r]
    simp [write]
  rw [revisited,stored _ (saved (scan g) a b).1]

theorem and_site (a b : Bool) : run (seed 8 a b) 300 70=(a && b) := by
  have x : (archive a b).testBit 68=(a && b) := by cases a <;> cases b <;> decide +kernel
  rw [revisited]
  exact (operand _ _ 68).trans x

end Rule30.Watched.Control.Store.Recall
