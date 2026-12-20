import Rule30.LampStopBorrowRoute

/-!
A uniform seven-tick instruction for every binary Boolean function of the
incoming borrow and a fresh literal. The 14 input sites and the current
state are disjoint. Twelve opcodes have a single literal site, at j-3.
-/
namespace Rule30.LampStop.Borrow.Command
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
open Plate (cell word quiet Band)

abbrev Op := Fin 16

/-- Low-to-high truth table entries for (g,q) = 00,10,01,11. -/
def gate (k : Op) (g q : Bool) := k.val.testBit (g.toNat+2*q.toNat)

def base (k : Op) := match k.val with
  | 0 => 7168
  | 1 => 12352
  | 2 => 13872
  | 3 => 10240
  | 4 => 8224
  | 5 => 16067
  | 6 => 64
  | 7 => 8880
  | 8 => 12976
  | 9 => 12352
  | 10 => 11971
  | 11 => 4128
  | 12 => 13824
  | 13 => 1856
  | 14 => 16128
  | _ => 11264

def mask (k : Op) := match k.val with
  | 5 | 10 => 60
  | 6 | 9 => 36
  | _ => 4

def plate (k : Op) (q : Bool) := base k ||| (if q then mask k else 0)
def code (k : Op) (q : Bool) := word 7 (plate k q)

@[simp] theorem size (k : Op) (q : Bool) : (code k q).length=7 := Plate.word_length _ _

set_option maxHeartbeats 20000000 in
theorem correct : ∀ (k : Op) (g q : Bool),
    finish (false,g) (code k q)=(false,gate k g q) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem seam : ∀ (k : Op) (q b : Bool),
    quiet 7 (plate k q) (plate k b)=true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem positions : ∀ (k : Op) (q : Bool), (plate k q).testBit 2=q ∧
    ∀ i : Fin 14, (plate k q).testBit i.val =
      if (mask k).testBit i.val then q else (base k).testBit i.val := by
  decide +kernel

/-- Rewrite just the literal copies, leaving the two-site state intact. -/
def set (x : Row) (j : Int) (k : Op) (b : Bool) : Row := fun i =>
  if j-14≤i ∧ i<j ∧ (mask k).testBit (j-1-i).toNat then b else x i

theorem single (x : Row) (j : Int) (k : Op) (b : Bool) (h : mask k=4) :
    set x j k b=put x (j-3) b := by
  funext i
  have t : ∀n : Fin 14, (4:Nat).testBit n.val=decide (n.val=2) := by decide
  by_cases r : j-14≤i ∧ i<j
  · have u : (4:Nat).testBit (j-1-i).toNat=decide ((j-1-i).toNat=2) :=
      t ⟨(j-1-i).toNat,by omega⟩
    rw [set,h,u,put]
    simp only [decide_eq_true_eq]
    congr 1
    apply propext
    omega
  rw [set,if_neg (by omega),put,if_neg (by omega)]

variable {x : Row} {j : Int} {g q : Bool} {k : Op} {v : List Digit}

theorem read (a : Port x j g (code k q++v)) : x (j-3)=q := by
  have h := (Plate.band a.first.data) 2 (by decide)
  rw [cell,show j-1-↑(2:Nat)=j-3 by omega,(positions k q).1] at h
  exact h

theorem act (a : Port x j g (code k q++v)) :
    Port (run x 7) (j-7) (gate k g q) v := by
  simpa only [size] using a.follow (correct k g q)

theorem change (a : Port x j g (code k q++v)) (b : Bool) :
    Port (set x j k b) j g (code k b++v) := by
  have s := Plate.band a.first.data
  have r : Band (set x j k b) j 7 (plate k b) := by
    intro i l
    have eq : (j-1-(j-1-↑i)).toNat=i := by omega
    rw [cell,set,eq]
    have e : x (j-1-i)=(plate k q).testBit i := s i l
    rw [e,(positions k b).2 ⟨i,l⟩,(positions k q).2 ⟨i,l⟩]
    by_cases t : (mask k).testBit i=true
    · rw [if_pos (by exact ⟨by omega,by omega,t⟩),if_pos t]
    rw [if_neg (by exact fun h => t h.2.2),if_neg t,if_neg t]
  have h : ∀i,2*7≤i → cell x j i=cell (set x j k b) j i := by
    intro i l
    rw [cell,cell,set,if_neg (by omega)]
  have e := Plate.isolate s r h (seam k q b)
  have tail := safe_part e (act a).data
  constructor
  · intro t l
    by_cases u : t<7
    · rw [List.getElem_append_left (by simpa)]
      exact r.read t u
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt u)]
    have p : t-(code k b).length<v.length := by simp at l ⊢;omega
    have f := tail _ p
    rw [Nat.zero_add,show j-↑(7:Nat)-1=j-1-↑(7:Nat) by omega,later,
      show 7+(t-(code k b).length)=t by rw [size];omega] at f
    exact (by rw [Nat.zero_add];exact f)
  · rw [←a.live]
    simp [set,readAt,run,show ¬j+1<j by omega]

theorem rewrite_literal (a : Port x j g (code k q++v)) (h : mask k=4) (b : Bool) :
    Port (run (put x (j-3) b) 7) (j-7) (gate k g b) v := by
  rw [←single x j k b h]
  exact act (change a b)

end Rule30.LampStop.Borrow.Command
