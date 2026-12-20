import Rule30.GridRevisitPulse23Logic

/-!
The pulse count computed by the mixed program is the third operand in
all tiles. Every requested finite prefix is simultaneous on a single
ordinary Rule 30 orbit. Positions are rays, with site t minus ray r.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Logic

def input (b : Bool) (v : List Op) (p q : Bank.Data) :=
  Rec.concat (bits b).testBit 80 (compile v (store p q false))

def stamp (b : Bool) (v : List Op) (m : Nat) :=
  Pulse23.date v (value v b.toNat) m

def lane (v : List Op) (i : Nat) := port v+372*i
def raw (x : Tape) (t n : Nat) := Rule30.run (RingScan.row x) t (↑t-↑n)

def evolve (a b s : Bool) (t : Nat) := Repeat.manyBits (List.replicate t cold) (word a b s)

variable {v : List Op} {b : Bool} {i m : Nat} {p q : Bank.Data}

theorem pin (b : Bool) (v : List Op) (p q : Bank.Data) :
    input b v p q 79=b ∧ ∀r,r≠79 → input b v p q r=input false v p q r := by
  constructor
  · cases b <;> rfl
  intro r l
  by_cases z : r<80
  · rw [input,input,Rec.concat,Rec.concat,if_pos z,if_pos z]
    exact (by decide +kernel : ∀u : Bool,∀t : Fin 80, t.val≠79 →
      (bits u).testBit t.val=(bits false).testBit t.val) b ⟨r,z⟩ l
  rw [input,input,Rec.concat,Rec.concat,if_neg z,if_neg z]

theorem periodic (v : List Op) (b : Bool) (p q : Bank.Data) (m : Nat)
    (z : ∀i,m≤i → p i=false ∧ q i=false) :
    Repeats (input b v p q) (80+(width v+2*cost v+372*m)) 372 := by
  apply joinRepeats
  apply compile_period
  intro i l
  rw [store,store,(z _ (by omega)).1,(z _ (by omega)).2,(z _ (by omega)).1,
    (z _ (by omega)).2,Nat.add_mod_right]

theorem loaded (l : Legal v b.toNat) (p q : Bank.Data) :
    drop (passes (input b v p q) (cost v+23*value v b.toNat)) (port v)=
      store p q (odd (value v b.toNat)) := by
  have z : ∀i<80,input b v p q i=(bits b).testBit i := fun i hi => if_pos hi
  have h : Counts (input b v p q) 80 b.toNat := by
    refine ⟨if b then 1 else 2,(Profile.launch z _).trans ?_⟩
    cases b <;> decide +kernel
  obtain ⟨u,d⟩ := arithmetic (s:=store p q false) h (Rec.tail _ _ _) l
  rw [passes_add]
  exact update u d

theorem window (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m) :
    Window (steps (input b v p q) (stamp b v m)) (lane v i) 372
      (tile (p i) (q i) (odd (value v b.toNat))) := by
  intro r hr
  have h := field (loaded l p q) i r hr
  rw [←run_eq,stamp,Pulse23.date,
    observe _ _ _ _ (by unfold depth;omega) (by unfold depth lane;omega)]
  exact h

theorem within {x : Tape} {n r t : Nat} {a b s : Bool}
    (w : Window x n 372 (tile a b s)) (u : 2*t≤r) (z : r<372) :
    steps x t (n+r)=(evolve a b s t).testBit r := by
  induction t generalizing r with
  | zero => exact w r z
  | succ t ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤r by omega)
    rw [Nat.add_comm 2 r,←Nat.add_assoc,steps,push,Nat.add_assoc n r 2,Nat.add_assoc n r 1,
      ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]
    unfold evolve
    rw [List.replicate_succ,Repeat.manyBits,←Repeat.next_ok,fill,push]

theorem sample (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m)
    (t r : Nat) (u : 2*t≤r) (z : r<372) :
    raw (input b v p q) (stamp b v m+t) (lane v i+r)=
      (evolve (p i) (q i) (odd (value v b.toNat)) t).testBit r := by
  have a := within (window l p q e) u z
  rw [←steps_add,←run_eq] at a
  simpa only [raw,atTime,Cascade.frame,Int.zero_add] using a

end Logic

end Rule30.Grid.Revisit.Pulse23
