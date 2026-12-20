import Rule30.GridRevisitPulse23Bank

/-!
A mixed arithmetic program on a one-cell input. Its final live counter
clocks a bank of independent bits. No evaluator provides the pulse count
or chooses the time-zero data from the answer.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def width : List Op → Nat
  | [] => 0
  | o::v => o.width+width v

def cost : List Op → Nat
  | [] => 0
  | o::v => o.fee.length+cost v

def value : List Op → Nat → Nat
  | [],j => j
  | o::v,j => value v (o.act j)

def Legal : List Op → Nat → Prop
  | [],_ => True
  | o::v,j => o.valid j ∧ Legal v (o.act j)

def compile : List Op → Tape → Tape
  | [],s => s
  | o::v,s => o.block (compile v s)

variable {x s : Tape} {n j k : Nat} {v : List Op} {b : Bool} {a : Bank.Data}

theorem arithmetic (h : Counts x n j) (d : drop x n=compile v s) (l : Legal v j) :
    Counts (passes x (cost v)) (n+width v) (value v j) ∧
    drop (passes x (cost v)) (n+width v)=s := by
  induction v generalizing x n j with
  | nil => exact ⟨h,d⟩
  | cons o v ih =>
    obtain ⟨u,r⟩ := Op.run (o:=o) (s:=compile v s) h d l.1
    rw [width,cost,value,passes_add,←Nat.add_assoc]
    exact ih u r l.2

def bits (b : Bool) := if b then 0xc7987ad026a8b559aaaf else 0x47987ad026a8b559aaaf
def start (b : Bool) (v : List Op) (a : Bank.Data) :=
  Rec.concat (bits b).testBit 80 (compile v (Bank.store a))
def port (v : List Op) := 80+width v

theorem pin (b : Bool) (v : List Op) (a : Bank.Data) :
    start b v a 79=b ∧ ∀i,i≠79 → start b v a i=start false v a i := by
  constructor
  · cases b <;> rfl
  intro i l
  by_cases p : i<80
  · rw [start,start,Rec.concat,Rec.concat,if_pos p,if_pos p]
    exact (by decide +kernel : ∀z : Bool,∀ t : Fin 80, t.val≠79 →
      (bits z).testBit t.val=(bits false).testBit t.val) b ⟨i,p⟩ l
  rw [start,start,Rec.concat,Rec.concat,if_neg p,if_neg p]

theorem boot (b : Bool) (v : List Op) (a : Bank.Data) : Counts (start b v a) 80 b.toNat := by
  have e : ∀i<80,start b v a i=(bits b).testBit i := fun i hi => if_pos hi
  refine ⟨if b then 1 else 2,(Profile.launch e _).trans ?_⟩
  cases b <;> decide +kernel

theorem ready (l : Legal v b.toNat) (a : Bank.Data) :
    Counts (passes (start b v a) (cost v)) (port v) (value v b.toNat) ∧
    drop (passes (start b v a) (cost v)) (port v)=Bank.store a :=
  arithmetic (boot b v a) (Rec.tail _ _ _) l

theorem write (l : Legal v b.toNat) (a : Bank.Data) :
    drop (passes (start b v a) (cost v+23*value v b.toNat)) (port v)=
      Bank.store (fun i => Release.bit (a i) (value v b.toNat)) := by
  obtain ⟨h,d⟩ := ready l a
  rw [passes_add]
  exact Bank.update h d

theorem markAt (l : Legal v b.toNat) (a : Bank.Data) (p : k≤value v b.toNat) :
    passes (start b v a) (cost v+(23*k+3)) (port v+12)=
      ((k==value v b.toNat) && !Release.bit (a 0) k) := by
  obtain ⟨h,d⟩ := ready l a
  rw [passes_add]
  exact Bank.arrival h d p

end Rule30.Grid.Revisit.Pulse23
