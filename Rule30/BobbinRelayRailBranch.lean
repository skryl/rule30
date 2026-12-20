import Rule30.BobbinRelayRailPatch

/-!
The OR instruction followed by arbitrary many ordinary register updates.
The two operands occur only in the initial register. The instruction
stock and the periodic exteriors are independent of that register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
open RingScan Shadow.Control
set_option Elab.async false

def input (u v : Bool) (f : Program) :=
  Rec.concat (register false (wire u v)) 36 (instruction (stock f 0))

def select (b : Bool) : State := if b then 1 else 3

def carry (f : Program) (b : Bool) (k : Nat) := update f 0 (select b) (k+1)

def pos (k : Nat) := 72+36*k
def readout (k : Nat) := time (k+2)

theorem start (u v : Bool) (f : Program) :
    Ready (input u v f) 36 (wire u v) (instruction (stock f 0)) := by
  have h : Rail.Holds (input u v f) 0 (wire u v) := by
    refine ⟨false,fun i l => ?_⟩
    rw [Nat.zero_add]
    exact if_pos l
  exact ⟨h.carries,Rec.tail _ _ _⟩

theorem operands (u v : Bool) (f : Program) :
    Stack.slice (passes (input u v f) 3) 40=(u,v,false) := by
  have h := (produced (start u v f)).1
  exact (show Stack.slice (passes (input u v f) 3) 40=
      Stack.slice (signal (wire u v) (value (wire u v))) 4 from
    Prod.ext (h 4 (by decide))
      (Prod.ext (h 5 (by decide)) (h 6 (by decide)))).trans (pair u v false).1

theorem live (u v : Bool) (f : Program) :
    Ready (passes (input u v f) 3) 72 (select (u || v)) (stock f 0) := by
  have h := next (start u v f)
  rw [(pair u v _).2.2,(pair u v false).2.1] at h
  exact h

theorem replaceOutput (u v b : Bool) (f : Program) :
    Ready (scan (replace (passes (input u v f) 2) 42 b)) 72 (select b) (stock f 0) := by
  have h := redirected (start u v f) b
  rw [(pair u v b).2.2] at h
  exact h

theorem advance {x : Tape} {j n : Nat} {a : State} {f : Program}
    (h : Ready x (n+36) a (stock f j)) :
    Rail.Holds (passes x 3) (n+36) (act (f j) a) ∧
    Ready (passes x 3) (n+36+36) (act (f j) a) (stock f (j+1)) := by
  rw [expose f j] at h
  have e := transfer h.active (show Ahead x n _ from h.tail)
  exact ⟨e.1,e.1.carries,e.2⟩

theorem bank {x : Tape} {b : Bool} {f : Program}
    (h : Ready x 72 (select b) (stock f 0)) (k : Nat) :
    Rail.Holds (passes x (3*(k+1))) (pos k) (carry f b k) ∧
    Ready (passes x (3*(k+1))) (pos k+36) (carry f b k) (stock f (k+1)) := by
  induction k with
  | zero => exact advance (n:=36) h
  | succ k ih =>
    have e : carry f b (k+1)=act (f (k+1)) (carry f b k) := by
      rw [carry,update,Nat.zero_add];rfl
    rw [e,show 3*(k+1+1)=3*(k+1)+3 by omega,passes_add,
      show pos (k+1)=pos k+36 by unfold pos;omega]
    exact advance ih.2

theorem retained (f : Program) (k : Nat) (b c : Bool) :
    carry f b k=carry f c k → b=c := by
  have h (n : Nat) : update f 0 (select b) n=update f 0 (select c) n → b=c := by
    induction n with
    | zero =>
      change select b=select c → b=c
      cases b <;> cases c <;> decide
    | succ n ih =>
      rw [update,update]
      exact fun e => ih (faithful _ _ _ e)
  exact h (k+1)

theorem ordinary (u v : Bool) (f : Program) (k : Nat) :
    view (passes (input u v f) (3*(k+2))) (pos k)=bits (carry f (u || v) k) := by
  rw [show 3*(k+2)=3+3*(k+1) by omega,passes_add]
  exact (bank (live u v f) k).1.view

theorem edited (u v b : Bool) (f : Program) (k : Nat) :
    view (passes (replace (passes (input u v f) 2) 42 b) (1+3*(k+1))) (pos k)=
      bits (carry f b k) := by
  rw [passes_add]
  exact (bank (replaceOutput u v b f) k).1.view

theorem tail (u v : Bool) (f : Program) (i : Nat) (l : 6≤i) :
    input u v f (72+i)=steps (stock f 0) 3 i := by
  rw [input,Rec.concat,if_neg (by omega),show 72+i-36=36+i by omega,
    instruction,Rec.concat,if_neg (by omega),show 36+i-36=i by omega,loadWindow _ _ _ l]

theorem exterior {f : Program} {j k : Nat} (l : 0<k)
    (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ n p, 0<p ∧ ∀ u v,Repeats (input u v f) n p := by
  obtain ⟨n,p,hp,h⟩ := ultimate l cycle
  refine ⟨78+n,p,hp,fun u v i hi => ?_⟩
  rw [show i=72+(i-72) by omega,Nat.add_assoc,tail _ _ _ _ (by omega),
    tail _ _ _ _ (by omega)]
  exact Rec.window _ _ _ _ (by omega) (fun r _ e => h _ (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
