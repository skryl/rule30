import Rule30.LampStopPlatePilot

/-!
Scan a fixed mask of a selected Track word. There is one data-bearing
trit packet per letter. A following classifier depends only on the
mask at that address. It preserves a previous hit, hence no bound on
the number of live symbols or on the distance between them.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 2400000

def clear (K : Nat → Bool) (w : Word) := ∀ j : Nat,K j=true → w[j]?≠some true
def tail (K : Nat → Bool) (i : Nat) := K (i+1)
def next (p k b : Bool) := p || (k && b)
def scan (K : Nat → Bool) (p : Bool) : Word → Bool
  | [] => p
  | b::w => scan (tail K) (next p (K 0) b) w

def data (b : Bool) : Fin 3 := if b then 2 else 1
def judge (k : Bool) : Commands := if k then [0,2,0,1,0] else [0,1,2,0,1]
def block (k b : Bool) : Commands := data b :: judge k
def program (K : Nat → Bool) : Word → Commands
  | [] => []
  | b::w => block (K 0) b ++ program (tail K) w
def finish (positive : Bool) : Commands := if positive then [0,0,0,0] else [0,2,0,1]
def loader (P : Word) (K : Nat → Bool) (positive : Bool) : Loader :=
  fun w => (stateBit false,Sail.idle P.length ++ (program K w ++ finish positive))
def code (P : Word) (K : Nat → Bool) (positive : Bool) := encoding (loader P K positive)
def width (P : Word) (l : Nat) := 2*P.length+6*l+4
def date (P : Word) (l : Nat) := 216*width P l+21

theorem clearCons (K : Nat → Bool) (b : Bool) (w : Word) :
    clear K (b::w) ↔ (K 0 && b)=false ∧ clear (tail K) w := by
  constructor
  · intro h
    constructor
    · have a := h 0
      cases u : K 0 <;> cases b <;> simp_all
    intro j
    exact h (j+1)
  rintro ⟨e,h⟩ (_|j)
  · cases u : K 0 <;> cases b <;> simp_all
  exact h j

theorem silent (K : Nat → Bool) (p : Bool) (w : Word) :
    scan K p w=false ↔ p=false ∧ clear K w := by
  induction w generalizing K p with
  | nil => simp [scan,clear]
  | cons b w ih => rw [scan,ih,next,Bool.or_eq_false_iff,clearCons,and_assoc]

theorem signal (K : Nat → Bool) (positive : Bool) (w : Word) :
    (scan K false w==positive)=true ↔ if positive then ¬clear K w else clear K w := by
  have d := silent K false w
  rw [eq_self,true_and] at d
  rw [beq_iff_eq,←d]
  cases positive <;> cases scan K false w <;> decide

theorem size (k b : Bool) : (block k b).length=6 := by cases k <;> rfl
theorem endSize (positive : Bool) : (finish positive).length=4 := by cases positive <;> rfl

theorem length (K : Nat → Bool) (w : Word) : (program K w).length=6*w.length := by
  induction w generalizing K with
  | nil => rfl
  | cons b w ih => rw [program,List.length_append,size,ih,List.length_cons];omega

theorem full (P w : Word) (K : Nat → Bool) (positive : Bool) :
    (loader P K positive w).2.length=width P w.length := by
  simp only [loader,List.length_append,length,endSize,Sail.idle,List.length_replicate,width]
  omega

theorem judgeActs (p k b : Bool) :
    trit.execute (trit.act (data b) (stateBit p)) (judge k)=stateBit (next p k b) := by
  decide +revert +kernel

theorem blockActs (p k b : Bool) :
    trit.execute (stateBit p) (block k b)=stateBit (next p k b) := judgeActs p k b

theorem endActs (p positive : Bool) :
    trit.execute (stateBit p) (finish positive)=stateBit (p==positive) := by
  decide +revert +kernel

theorem acts (K : Nat → Bool) (p : Bool) (w : Word) :
    trit.execute (stateBit p) (program K w)=stateBit (scan K p w) := by
  induction w generalizing K p with
  | nil => rfl
  | cons b w ih => rw [program,Machine.execute_append,blockActs,ih,scan]

theorem loaded (P w : Word) (K : Nat → Bool) (positive : Bool) :
    Live ((code P K positive).row w) (stateBit false)
      (Sail.idle P.length ++ (program K w ++ finish positive)) :=
  Shuttle.Switch.start (loader P K positive) w

theorem beginAt (P w : Word) (K : Nat → Bool) (positive : Bool) :
    Live (run ((code P K positive).row w) (432*P.length)) (stateBit false)
      (program K w ++ finish positive) := by
  have q := (loaded P w K positive).skip
  rw [Sail.wait,Sail.idle,List.length_replicate,←Nat.mul_assoc] at q
  exact q

theorem train (P w : Word) (K : Nat → Bool) (positive : Bool) (t : Nat) :
    pulse.fires (run ((code P K positive).row w) t) ↔ date P w.length≤t ∧
      (t-date P w.length)%17=0 ∧ (if positive then ¬clear K w else clear K w) := by
  have a := (loaded P w K positive).alarm (p:=scan K false w==positive)
    (by rw [Machine.execute_append,Sail.wait,Machine.execute_append,acts,endActs]) t
  have l := full P w K positive
  rw [loader] at l
  dsimp only at l
  rw [l,signal] at a
  exact a

theorem detects (P w : Word) (K : Nat → Bool) (positive : Bool) :
    pulse.eventually ((code P K positive).row w) ↔ if positive then ¬clear K w else clear K w := by
  constructor
  · rintro ⟨t,h⟩
    exact ((train _ _ _ _ _).mp h).2.2
  exact fun h => ⟨_,(train _ _ _ _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem common (P w v : Word) (K J : Nat → Bool) (positive other : Bool)
    (e : w.length=v.length) (j : Int) (l : j≤ -↑(216*width P w.length:Nat)) :
    (code P K positive).row w j=(code P J other).row v j := by
  apply independent (f:=loader P K positive) (g:=loader P J other)
  · rw [full,full,e]
  rw [full];exact l

end Rule30.LampStop.Mask
