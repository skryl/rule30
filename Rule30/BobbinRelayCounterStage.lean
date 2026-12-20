import Rule30.BobbinRelayCounterScan

/-!
One release after each instruction. HALT can repeat at later stages,
including after the source has stopped. The other tables cannot
ring. The shape does not depend on any instruction or operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Atom)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m j k n : Nat} {q : Label m} {v : Atom m → Bool} {i : Value} {a c : Codebook}

def mark : Result → Value
  | .bell => 4
  | r => Pages.store r.bit false
def reset : Map := fun i => if i=4 then Pages.store false false else i
def intake : Map := fun i => ready (!Pages.address i)
def release : Map := fun i => if i=won .bell then 4 else Pages.store (i==won .high) false
def work (q : Label m) (v : Atom m → Bool) (j : Nat) : Codebook :=
  reset :: Pages.swap :: intake :: scan q v (proposals q j)
def stage (q : Label m) (v : Atom m → Bool) (j : Nat) := work q v j ++ [release]
def stages (q : Label m) (v : Atom m → Bool) : Nat → Codebook
  | 0 => []
  | n+1 => stages q v n ++ stage q v n
def clock (q : Label m) (n : Nat) := (stages q (fun _ => false) n).length

theorem prime (r : Result) : reset (mark r)=Pages.store r.bit false := by cases r <;> rfl
theorem enter (b : Bool) : intake (Pages.store (!b) false)=ready b := by cases b <;> rfl
theorem answer (r : Result) : release (won r)=mark r := by cases r <;> rfl
theorem marked (r : Result) : mark r=4 ↔ r=.bell := by cases r <;> decide

theorem step (p : Table m) (s : State m) (j : Nat) :
    eval (stage s.pc (readout p s) j) (mark (before p s j))=mark (actual p s j) := by
  simp only [stage,join,work,eval,prime,Pages.pair,enter,verified,answer]

theorem done (p : Table m) (s : State m) (n : Nat) :
    eval (stages s.pc (readout p s) n) (mark .low)=mark (before p s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stages,join,ih,step];rfl

theorem scan_length (q : Label m) (v z : Atom m → Bool) (ws : List (Path m)) :
    (scan q v ws).length=(scan q z ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (block v (trial q w) ++ scan q v ws).length=
      (block z (trial q w) ++ scan q z ws).length
    simp only [List.length_append,block,attempt,checks,List.length_cons,List.length_map,ih]

theorem timing (q : Label m) (v : Atom m → Bool) (n : Nat) :
    (stages q v n).length=clock q n := by
  unfold clock
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stages,stage,work,List.length_append,List.length_cons,ih,
      scan_length q v (fun _ => false) (proposals q n)]

theorem elapsed (q : Label m) (v : Atom m → Bool) (j : Nat) :
    clock q (j+1)=clock q j+(work q v j).length+1 := by
  rw [←timing q v (j+1),stages,stage,List.length_append,List.length_append,timing,
    List.length_singleton,Nat.add_assoc]

theorem growing (q : Label m) (j : Nat) : clock q j<clock q (j+1) := by
  rw [elapsed q (fun _=>false)]
  omega

theorem ordered (q : Label m) (l : j≤n) : clock q j≤clock q n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (growing _ _))

theorem atLeft (h : k≤a.length) : Serial.value (a++c) i k=Serial.value a i k := by
  rw [Serial.value,List.take_append_of_le_length h];rfl
theorem atRight (h : a.length≤k) :
    Serial.value (a++c) i k=Serial.value c (eval a i) (k-a.length) := by
  conv => lhs; rw [Serial.value,←Nat.add_sub_of_le h,List.take_append,join]
  rfl
theorem complete (a : Codebook) (i : Value) : Serial.value a i a.length=eval a i := by
  rw [Serial.value,List.take_length]

def Quiet (fs : Codebook) := ∀f∈fs,∀i : Value,i≠4 → f i≠4

theorem safe (q : Label m) (v : Atom m → Bool) (ws : List (Path m)) :
    Quiet (scan q v ws) := by
  intro f h i z
  obtain ⟨w,_,u⟩ := List.mem_flatMap.mp h
  simp only [block,attempt,checks,List.mem_append,List.mem_cons,List.mem_map,
    List.not_mem_nil,or_false] at u
  rcases u with (rfl|⟨a,_,rfl⟩)|rfl
  · unfold launch;split <;> first | exact z | decide
  · unfold query;split
    · generalize (trial q w).need=b;cases b <;> decide
    exact z
  unfold record;split
  · generalize (trial q w).out=r;cases r <;> decide
  exact z

theorem silent (u : Quiet a) (e : i≠4) (k : Nat) : Serial.value a i k≠4 := by
  have g (fs : Codebook) (h : Quiet fs) (i : Value) (z : i≠4) : eval fs i≠4 := by
    induction fs generalizing i with
    | nil => exact z
    | cons f fs ih =>
      exact ih (fun a l => h a (by simp [l])) _ (h _ (by simp) i z)
  exact g _ (fun a l => u a (List.mem_of_mem_take l)) _ e

theorem working (q : Label m) (v : Atom m → Bool) (r : Result) (j : Nat) :
    ∀k>0,Serial.value (work q v j) (mark r) k≠4 := by
  intro k l
  match k with
  | 0 => contradiction
  | 1 => change reset (mark r)≠4;cases r <;> decide
  | 2 => change Pages.swap (reset (mark r))≠4;cases r <;> decide
  | k+3 =>
    change Serial.value (scan q v (proposals q j)) (intake (Pages.swap (reset (mark r)))) k≠4
    rw [prime,Pages.pair,enter]
    exact silent (safe _ _ _) (by cases r <;> decide) k

end Rule30.ForwardLoom.Bobbin.Relay.Counter
