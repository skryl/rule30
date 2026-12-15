import Rule30.CompassQueueFlareNorRun

/-! Both boundaries of a prepared row give quantitative bounds
before the promotion. Once the negative branch has closed, the
shield prevents a later copy of a more distant destination. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Back (ahead)
open Prefix (End)
open Center.Reverse (word short)
open Center (word_bit)

def right (m u : Nat) : Int := 41+103*↑(depth m)+↑u
def left (m u : Nat) : Int := ahead (depth m)-32*↑(depth m-u:Nat)
def sample (m u : Nat) (b : Bool) := run (code.row (tape m b)) u

private theorem tail {x : Row} {r : Int} (h : ∀ i>r,x i=false) (t : Nat) :
    run x t (r+↑t)=x r ∧ ∀ i>r+↑t,run x t i=false := by
  induction t with
  | zero => simpa [run] using And.intro (rfl : x r=x r) h
  | succ t ih =>
    constructor
    · rw [run,Rule30.step,show r+↑(t+1:Nat)-1=r+↑t by omega,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega)]
      simp [localRule]
    intro i hi
    rw [run,Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem marker (m u : Nat) (b : Bool) : End (sample m u b) (right m u) := by
  let t := depth m
  let x := code.row (tape m b)
  let r := ahead t+33-↑t
  have g : ∀ i>r,x i=false := by
    unfold x
    rw [placed]
    exact (Back.earlier (blank _ _) _).2
  have z : x r=false := by
    rw [←(tail g t).1,show x=code.row (tape m b) from rfl,arrived]
    exact blank _ _ _ (by unfold r ahead t;omega)
  have s : ∀ i>r-1,x i=false := by
    intro i hi
    by_cases e : i=r
    · rw [e,z]
    exact g _ (by omega)
  have a : x (r-1)=true := by
    rw [←(tail s t).1,show x=code.row (tape m b) from rfl,arrived,
      show r-1+↑t=site (8*t)+18+↑(14:Nat) by unfold r ahead;omega,
      high _ _ 14,cropped]
    cases b
    · rw [show (after m false).take 2=[true,false] from rfl];decide +kernel
    rw [show (after m true).take 2=[true,true] from rfl];decide +kernel
  rw [show right m u=r-1+↑u by unfold r right t ahead site;omega]
  exact ⟨(tail s u).1.trans a,(tail s u).2⟩

theorem wall (m u : Nat) (b : Bool) (e : u≤depth m) :
    Base (sample m u b) (left m u) (47-71*↑(depth m-u:Nat)) := by
  rw [sample,placed]
  exact Back.wall (t:=depth m) (rest _ _).1 (blank _ _) e

private theorem misses : ∀ k : Fin 11,
    (shield k.val).testBit (word (fun i => bit (18+39*↑k.val+i)) 0 9)=false := by
  decide +kernel

theorem barrier {x : Row} {n u : Nat} {a p : Int}
    (h : Rounds.Protected x n u) (b : Base x a p) (l : gate n+9≤a) : False := by
  let k : Fin 11 := ⟨u%11,by omega⟩
  let v : Row := fun i => bit (18+39*↑k.val+i)
  have w : word x (gate n) 9=word v 0 9 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<9
    · rw [word_bit _ _ g,word_bit _ _ g,b _ (by omega),
        same (i:=p+(gate n+↑i-a)) (j:=p+(gate n+↑i-143-a)) (by omega),
        ←b (gate n+↑i-143) (by omega),h.1 _ (by omega)]
      exact same (by simp only [k];omega)
    have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) z),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) z)]
  have z := h.2
  rw [w,show (shield (u%11)).testBit (word v 0 9)=false from misses k] at z
  exact Bool.noConfusion z

theorem separate {m p u i : Nat} (h : u≤depth m) (_k : i≤depth p)
    (l : m<p) (r : right m u=right p i) :
    sample m u false≠sample p i false := by
  let j := depth m-u
  let d := depth p-i-j
  have f : 9≤d := by unfold d j right depth at *;omega
  have e : run (board (8*depth m) (after m false)) d=
      board (8*depth p) (after p false) → False := by
    intro g
    have z := Rounds.closes (rest (8*depth m) (after m false)).ready.armed (Rounds.initial _ _)
      (negative (by intro v;cases v))
    have v := Rounds.persist z (d-9)
    rw [←run_add,Nat.add_sub_of_le f,g] at v
    exact barrier v (rest _ _).1 (by unfold gate site depth;omega)
  intro v
  apply e
  rw [←arrived,show depth m=u+j by unfold j;omega,run_add,
    show run (code.row (tape m false)) u=run (code.row (tape p false)) i from v,
    ←run_add,←run_add,show i+(j+d)=depth p by unfold d j right depth at *;omega,arrived]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
