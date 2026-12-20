import Rule30.BobbinRelayCounterCompactSwitch
import Rule30.HiddenTileHollySerialPrefix

/-!
A reusable return. A live bit survives every failed clause. A single
success locks the state permanently. Each subsequent stage emits a
fresh alarm even if all remaining tests are false. A stage reads
guards that are constants, the held bit or its complement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
open Counter (join ready Quiet)
set_option Elab.async false

abbrev Guard := Bool → Bool
abbrev Clause := List Guard
abbrev Batch := List Clause
abbrev Script := Nat → Batch

def passed (b : Bool) (c : Clause) := c.all (fun f => f b)
def accept (b : Bool) (s : Batch) := s.any (passed b)
def hit (s : Script) (b : Bool) : Nat → Bool
  | 0 => false
  | j+1 => hit s b j || accept b (s j)

def seat (b z : Bool) : Value := if z then 4 else Pages.store b false
def slot (b z : Bool) : Value := if z then 6 else ready b
def test (b : Bool) : Value := if b then 7 else 5
def lift : Map := fun i => seat (i==2) false
def reset : Map := fun i => if i=4 then 2 else i
def openGate : Map := fun i => if i=6 then 6 else ready (!Pages.address i)
def begin : Map := fun i => if i=0 then 5 else if i=1 then 7 else i
def evaluate (g : Guard) : Map := fun i =>
  if i=5 ∧ g false=false then 0 else if i=7 ∧ g true=false then 1 else i
def win : Map := fun i => if i=5 ∨ i=7 then 6 else i
def release : Map := fun i => if i=6 then 4 else Pages.store (i==1) false

def clause (c : Clause) : Codebook := begin :: c.map evaluate ++ [win]
def scan (s : Batch) : Codebook := s.flatMap clause
def tail (s : Batch) : Codebook := openGate :: scan s ++ [release]
def stage (s : Batch) : Codebook := reset :: Pages.swap :: tail s
def stages (s : Script) : Nat → Codebook
  | 0 => []
  | j+1 => stages s j ++ stage (s j)
def elapsed (s : Script) (j : Nat) := (stages s j).length

theorem held (b : Bool) : lift (code b)=seat b false := by cases b <;> rfl

theorem stable (b z : Bool) (c : Clause) :
    eval (c.map evaluate) (slot b z)=slot b z := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.map_cons,eval,show evaluate g (slot b z)=slot b z by
      cases z <;> cases b <;> rfl,ih]

theorem tested (b : Bool) (c : Clause) :
    eval (c.map evaluate) (test b)=if passed b c then test b else ready b := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    have e : evaluate g (test b)=if g b then test b else ready b := by
      cases b <;> simp [evaluate,test,ready] <;> cases h : g false <;> cases k : g true <;> decide
    have h : eval (c.map evaluate) (ready b)=ready b := stable b false c
    rw [List.map_cons,eval,e,passed,List.all_cons]
    cases g b <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,
      h,ih,passed]

theorem check (b z : Bool) (c : Clause) :
    eval (clause c) (slot b z)=slot b (z || passed b c) := by
  rw [clause,join,eval,eval]
  cases z with
  | true =>
    rw [eval,show begin (slot b true)=slot b true by rfl,stable]
    rfl
  | false =>
    rw [eval,show begin (slot b false)=test b by cases b <;> rfl,tested]
    cases passed b c <;> cases b <;> rfl

theorem result (b z : Bool) (s : Batch) :
    eval (scan s) (slot b z)=slot b (z || accept b s) := by
  induction s generalizing z with
  | nil => rw [accept,List.any_nil,Bool.or_false];rfl
  | cons c s ih =>
    rw [scan,List.flatMap_cons,join,check,←scan,ih,accept,accept,List.any_cons,
      Bool.or_assoc]

theorem prepared (b z : Bool) : openGate (Pages.swap (reset (seat b z)))=slot b z := by
  cases b <;> cases z <;> rfl

theorem emit (b z : Bool) : release (slot b z)=seat b z := by cases b <;> cases z <;> rfl

theorem update (s : Batch) (b z : Bool) :
    eval (stage s) (seat b z)=seat b (z || accept b s) := by
  simp only [stage,tail,join,eval,prepared,result,emit]

theorem done (s : Script) (b : Bool) (j : Nat) :
    eval (stages s j) (seat b false)=seat b (hit s b j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stages,join,ih,update,hit]

theorem safe (s : Batch) : Quiet (openGate :: scan s) := by
  intro f g i z
  rcases List.mem_cons.mp g with rfl|u
  · exact (by decide : ∀v : Value,openGate v≠4) i
  obtain ⟨_,_,e⟩ := List.mem_flatMap.mp u
  simp only [clause,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at e
  rcases e with (rfl|⟨a,_,rfl⟩)|rfl
  · exact (by decide : ∀v : Value,v≠4 → begin v≠4) i z
  · unfold evaluate;split
    · decide
    split <;> first | exact z | decide
  exact (by decide : ∀v : Value,v≠4 → win v≠4) i z

theorem silent (s : Batch) (b z : Bool) (k : Nat)
    (e : 0<k) (l : k<(stage s).length) :
    Serial.value (stage s) (seat b z) k≠4 := by
  cases k with
  | zero => contradiction
  | succ k =>
    cases k with
    | zero => change reset (seat b z)≠4;cases b <;> cases z <;> decide
    | succ k =>
      change Serial.value (tail s) (Pages.swap (reset (seat b z))) k≠4
      simp only [stage,tail,List.length_cons,List.length_append,List.length_nil] at l
      rw [tail,Counter.atLeft (by simp only [List.length_cons];omega)]
      exact Counter.silent (safe s) (by cases b <;> cases z <;> decide) k

end Rule30.ForwardLoom.Bobbin.Relay.Latch
