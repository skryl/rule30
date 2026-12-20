import Rule30.BlankCodeSchedule

/-!
Inverse scan through t rows simultaneously. The carry at i
records two cells of each preceding row. Scanning the current
cell recovers one predecessor and passes it to the next row.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Back

def pack (l r : Bool) (z : Nat) := l.toNat+2*r.toNat+4*z

def state (x : Row) : Nat → Int → Nat
  | 0, _ => 0
  | t+1, i => pack (run x t i) (run x t (i+1)) (state x t (i-1))

def enter : Nat → Bool → Nat → Nat
  | 0,_,_ => 0
  | t+1,a,z =>
    let v := a ^^ decide (z%4≠0)
    pack v (decide (z%2=1)) (enter t v (z/4))

theorem unpack (t z : Nat) (v l r : Bool) :
    enter (t+1) (localRule v l r) (pack l r z) = pack v l (enter t v z) := by
  have a : (pack l r z)%4=l.toNat+2*r.toNat := by
    cases l <;> cases r <;> simp only [pack,Bool.toNat_false,Bool.toNat_true] <;> omega
  have d : (pack l r z)/4=z := by
    cases l <;> cases r <;> simp only [pack,Bool.toNat_false,Bool.toNat_true] <;> omega
  have e : (pack l r z)%2=l.toNat := by
    cases l <;> simp only [pack,Bool.toNat_false,Bool.toNat_true] <;> omega
  rw [enter,a,d,e]
  cases l <;> cases r <;> cases v <;> rfl

theorem read (x : Row) (t : Nat) (i : Int) :
    enter t (run x t i) (state x t i)=state x t (i-1) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [state,run,step,unpack,ih,state,Int.sub_add_cancel]

theorem left (a : Edge x b) (h : i<b-↑t) : state x t i=0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [state,(a.after _).2 _ (by omega),(a.after _).2 _ (by omega),ih (by omega)]
    rfl

theorem right (f : Whole x b c) (h : c+↑t≤i) : state x t i=0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [state,(f.after _).ends _ (by omega),(f.after _).ends _ (by omega),ih (by omega)]
    rfl

def scan (t w : Nat) : Nat → Nat → Nat
  | 0, z => z
  | n+1,z => scan t w n (enter t (w.testBit n) z)

theorem scanned (w : Nat) (h : ∀j : Nat, j<n → w.testBit j=run x t (i+↑j)) :
    scan t w n (state x t (i+↑n-1))=state x t (i-1) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,show i+↑(n+1)-1=i+↑n by omega,h _ (by omega),read]
    exact ih (fun j p => h _ (by omega))

end Back

end Rule30.BlankCode
