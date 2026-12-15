import Rule30.QuickLibraryPaceCross

/-!
The selected bit is the address at the next record and controls all
five delays before that record. No address list is loaded.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet
set_option exponentiation.threshold 300

def body : List Record → List Tile
  | [] => [.merge]
  | d::s => .data d :: (List.replicate 5 .delay ++ body s)

def score (a : Bool) : List Record → Nat
  | [] => 0
  | d::s => (select a d).toNat+score (select a d) s

def duration (a : Bool) : List Record → Nat
  | [] => 84
  | d::s => 192+(5*wait (select a d)+duration (select a d) s)

theorem body_width (s : List Record) : span (body s)=1264*s.length+116 := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    change 274+(198+(198+(198+(198+(198+span (body s))))))=_
    rw [ih,List.length_cons]
    omega

theorem score_bound (a : Bool) (s : List Record) : score a s≤s.length := by
  induction s generalizing a with
  | nil => exact Nat.le_refl _
  | cons d s ih =>
    rw [score,List.length_cons]
    have := ih (select a d)
    cases b : select a d <;> rw [b] at this <;> simp [Bool.toNat] <;> omega

theorem timing (a : Bool) (s : List Record) :
    duration a s+60*score a s=912*s.length+84 := by
  induction s generalizing a with
  | nil => rfl
  | cons d s ih =>
    rw [duration,score,List.length_cons]
    have := ih (select a d)
    cases b : select a d <;> rw [b] at this <;> simp [Bool.toNat,wait] <;> omega

theorem delays (a : Bool) {s : List Tile} {t dst : Nat} (h : Cross s (tag a) dst t) (m : Nat) :
    Cross (List.replicate m .delay ++ s) (tag a) dst (m*wait a+t) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,Nat.succ_mul,
      show m*wait a+wait a+t=wait a+(m*wait a+t) by omega]
    exact (delay a).cons ih

theorem scan (a : Bool) (s : List Record) :
    Cross (body s) (tag a) pulse (duration a s) := by
  induction s generalizing a with
  | nil => exact merge a
  | cons d s ih =>
    rw [body,duration]
    exact (data a d).cons (delays _ (ih (select a d)) 5)

structure Loaded (x : Row) (j : Int) (a : Bool) (s : List Record) : Prop where
  header : Has x j 32 (launch a)
  data : Bed x j 0 (body s)

def runTime (a : Bool) (s : List Record) := 11+duration a s

theorem run_time (a : Bool) (s : List Record) :
    runTime a s+60*score a s=912*s.length+95 := by
  unfold runTime
  have := timing a s
  omega

theorem Loaded.arrive {x : Row} {j : Int} {a : Bool} {s : List Record} (h : Loaded x j a s) :
    let i := j-↑(span (body s))
    Has (run x (runTime a s)) (i+↑(runTime a s)) 10 pulse ∧
      Guard x i 0 (runTime a s) := by
  have u := begin h.header
  have g : Guard x j 0 11 := fun t ht => by rw [Nat.zero_add];exact u.2 t ht
  obtain ⟨stop,edge⟩ := (scan a s).pass (h.data.after g) u.1
  rw [show j+↑(11:Nat)-↑(span (body s))=j-↑(span (body s))+↑(11:Nat) by omega] at stop edge
  simp only [runTime,run_add]
  rw [show j-↑(span (body s))+↑(11+duration a s:Nat)=
    j-↑(span (body s))+↑(11:Nat)+↑(duration a s) by omega]
  exact ⟨stop,(h.data.guard g).concat edge⟩

end Rule30.Quick.Seven.Library.Braid.Pace
