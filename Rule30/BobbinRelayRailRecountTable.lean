import Rule30.BobbinRelayRailCountBranch

/-!
A six-site extension of a generated S5 register prepares a new
counter. Label one forces a complete count-zero profile. All other
used labels force a single hot marker. A final 28-site wave then
returns count one or zero respectively.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
open RingScan Carry Shadow.Control
set_option Elab.async false

def Slit (l d : Nat) (a : Nat) (r : Carry) (b : Nat) :=
  ∀ q : Fin 3,carry (trit q) a.testBit (l+d)=r ∧
    ∀ i : Fin l,send (trit q) a.testBit (d+i.val)=b.testBit i.val

instance (l d a : Nat) (r : Carry) (b : Nat) : Decidable (Slit l d a r b) := by
  unfold Slit;infer_instance

theorem peel {x : Tape} {n l d a b k : Nat} {r : Carry} {t : Trace}
    (h : Window x n (l+d) a.testBit) (u : Slit l d a r b)
    (next : Window (scan x) (n+d) l b.testBit → trace (scan x) (n+d+l) k=t) :
    trace x (n+(l+d)) (k+1)=r::t := by
  have digits (q : Carry) : ∃ i,trit i=q := by
    cases q
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨j,hj⟩ := digits (state x n)
  have e : state x (n+(l+d))=r := by
    rw [along,sameCarry (x:=drop x n) (y:=a.testBit) h,←hj]
    exact (u j).1
  rw [trace,e,show n+(l+d)=n+d+l by omega,next]
  intro i hi
  rw [Nat.add_assoc,h.send _ (by omega),←hj]
  exact (u j).2 ⟨i,hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem table :
    Slit 39 3 0xe1801e03c4 cold 0x40ffd3fa7 ∧
    Slit 33 6 0x40ffd3fa7 hot 0x1efd24b49 ∧
    Slit 29 4 0x1efd24b49 warm 0x992db8b ∧
    Slit 25 4 0x992db8b hot 0x186d467 ∧
    Slit 14 11 0x186d467 cold 0xf45 ∧
    Slit 11 3 0xf45 hot 0x697 ∧
    Slit 6 5 0x697 cold 0xb ∧
    Slit 2 4 0xb hot 0x3 := by decide +kernel

def extended (b : Bool) (a : State) : Tape := (0xe000000000 + Rail.code b a).testBit

set_option maxRecDepth 16384 in
theorem highCase {x : Tape} {n : Nat} {b : Bool}
    (h : Window x n 42 (extended b 1)) : Holds x (n+42) 0 := by
  have q : extended b 1=(0xe1801e03c4 : Nat).testBit := by cases b <;> rfl
  rw [q] at h
  change trace x (n+42) 8=[cold,hot,warm,hot,cold,hot,cold,hot]
  obtain ⟨a,b,c,d,e,f,g,i⟩ := table
  refine peel h a ?_
  intro h;refine peel h b ?_
  intro h;refine peel h c ?_
  intro h;refine peel h d ?_
  intro h;refine peel h e ?_
  intro h;refine peel h f ?_
  intro h;refine peel h g ?_
  intro h;exact peel h i fun _ => rfl

theorem lowCase {x : Tape} {n : Nat} {a : State} {b : Bool}
    (h : Window x n 42 (extended b a)) (s : a≠0) (t : a≠1) :
    trace x (n+42) 1=[hot] := by
  have e (a : State) (b : Bool) : a≠0 → a≠1 →
      Slit 0 42 (0xe000000000 + Rail.code b a) hot 0 := by
    decide +revert +kernel
  exact peel h (e _ _ s t) fun _ => rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
