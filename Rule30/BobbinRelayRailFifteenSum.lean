import Rule30.BobbinRelayRailFifteenGateRun

/-! A consecutive list of independent two-input gates adds its total
to the count. A full incoming pulse leaves every panel intact. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Block := List (Bool × Bool)

def extent (z : Block) := 504*z.length

def layout : Block → Tape
  | [] => fun _ => false
  | (a,b)::s => Rec.concat (panel a b) 504 (layout s)

def total : Block → Nat
  | [] => 0
  | (a,b)::s => gain a b+total s

def Here (x : Tape) (n : Nat) (z : Block) := Window x n (extent z) (layout z)

variable {x : Tape} {i j n : Nat} {a b : Bool} {z : Block}

theorem line (a b : Bool) (z : Block) : extent ((a,b)::z)=504+extent z := by
  simp only [extent,List.length_cons];omega

theorem parts : Here x n ((a,b)::z) ↔ Window x n 504 (panel a b) ∧ Here x (n+504) z := by
  simp only [Here,Window,line,layout,Rec.concat]
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega)).trans (if_pos hi),?_⟩
    intro i hi
    rw [Nat.add_assoc,h _ (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  · rintro ⟨v,w⟩ i hi
    split
    · exact v i (by omega)
    rw [show n+i=n+504+(i-504) by omega,w _ (by omega)]

theorem sum (h : Has x n i) (v : Here x n z) :
    Has x (n+extent z) (i+total z) := by
  induction z generalizing n i with
  | nil => exact h
  | cons p z ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨s,t⟩ := parts.mp v
    rw [line,total,←Nat.add_assoc,←Nat.add_assoc]
    exact ih (addGate h s) t

theorem againAll (h : Has x n i) (v : Here x n z) (l : j≤i) :
    Here (passes x (15*j)) n z := by
  induction z generalizing n i with
  | nil => exact fun r hr => False.elim (Nat.not_lt_zero r hr)
  | cons p z ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨s,t⟩ := parts.mp v
    exact parts.mpr ⟨preserve h s l,ih (addGate h s) t (by omega)⟩

theorem total_join (z w : Block) : total (z++w)=total z+total w := by
  induction z with
  | nil => simp [total]
  | cons p z ih =>
    obtain ⟨a,b⟩ := p
    rw [List.cons_append,total,total,ih,Nat.add_assoc]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
