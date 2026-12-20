import Rule30.TagRelaySixteenMatrix

/-!
A certificate for two moving fronts. One check per front protects
against arbitrary eastern continuations. The coverage check locates,
for every ray, a common bit clock and a later common gate clock.
-/
namespace Rule30.TrackSpool.Quotient.Field
open TagRelay.Sixteen.Ending (check Prefix)
open Plan.Packed (update ones ones_bit)
open Packet (Has agree)
open Ruler (frame)

structure Path where
  width : Nat
  word : Nat
  proof : Nat

def Path.next (u : Path) : Path :=
  ⟨u.width-2+(u.proof &&& 7),update 1 u.word,u.proof >>> 67⟩

def Path.after (u : Path) : Nat → Path
  | 0 => u
  | t+1 => u.next.after t

variable {x y : Row} {m n i t : Nat} {u v : Path}

theorem Path.append (u : Path) (a t : Nat) :
    (u.after a).after t=u.after (a+t) := by
  induction a generalizing u with
  | zero => rw [after,Nat.zero_add]
  | succ a ih => rw [after,ih,Nat.succ_add,after]

def Path.Valid (u : Path) (n : Nat) (m : Nat := 0xffffffffffffffff) :=
  check 0 0 n u.width u.word m u.proof=true

theorem Path.cut (g : u.Valid n m) (h : t≤n) :
    check (u.after t).width (u.after t).word t u.width u.word m u.proof=true := by
  induction t generalizing n u m with
  | zero => simp [after,check,agree]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Valid,check,Bool.and_eq_true] at g
      rw [after,check,Bool.and_eq_true]
      exact ⟨g.1,ih (n:=n) (u:=u.next) (m:=u.proof >>> 3 &&& 0xffffffffffffffff) g.2 (by omega)⟩

theorem Path.visible (g : u.Valid n m) (a : Prefix x u.width u.word m) (h : t≤n) :
    Has (frame x t) 0 (u.after t).width (u.after t).word :=
  (a.advance (Path.cut g h)).1

def lit (u v : Path) :=
  (u.word ^^^ v.word) &&& v.word &&& ones (min u.width v.width)

def off (u v : Path) :=
  (((u.word ||| v.word) >>> 1) ^^^ ones (min u.width v.width-1)) &&&
    ones (min u.width v.width-1)

def Lit (u v : Path) (i : Nat) :=
  i<u.width ∧ i<v.width ∧ u.word.testBit i=false ∧ v.word.testBit i=true

def Off (u v : Path) (i : Nat) :=
  i+1<u.width ∧ i+1<v.width ∧ u.word.testBit (i+1)=false ∧ v.word.testBit (i+1)=false

theorem has_lit (h : (lit u v).testBit i=true) : Lit u v i := by
  simp only [lit,Nat.testBit_and,Nat.testBit_xor,ones_bit,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have k := h.1.2
  rw [k,Bool.xor_true,Bool.not_eq_true'] at h
  exact ⟨by omega,by omega,h.1.1,k⟩

theorem has_off (h : (off u v).testBit i=true) : Off u v i := by
  simp only [off,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
    ones_bit,Bool.and_eq_true] at h
  have k := of_decide_eq_true h.2
  rw [h.2,Bool.xor_true,Bool.not_eq_true',Bool.or_eq_false_iff,Nat.add_comm 1 i] at h
  exact ⟨by omega,by omega,h.1⟩

structure Log where
  seen : Nat
  quiet : Nat

def log (u v : Path) : Nat → Log
  | 0 => ⟨0,0⟩
  | n+1 =>
    let r := log u.next v.next n
    let q := r.quiet ||| off u v
    ⟨r.seen ||| (lit u v &&& q),q⟩

theorem quiet (h : (log u v n).quiet.testBit i=true) :
    ∃s,s<n ∧ Off (u.after s) (v.after s) i := by
  induction n generalizing u v with
  | zero => simp [log] at h
  | succ n ih =>
    simp only [log,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨s,d,g⟩ := ih h
      exact ⟨s+1,by omega,g⟩
    exact ⟨0,by omega,has_off h⟩

theorem witness (h : (log u v n).seen.testBit i=true) :
    ∃t s,t≤s ∧ s<n ∧ Lit (u.after t) (v.after t) i ∧ Off (u.after s) (v.after s) i := by
  induction n generalizing u v with
  | zero => simp [log] at h
  | succ n ih =>
    rw [log] at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with h|⟨l,q⟩
    · obtain ⟨t,s,d,m,p,g⟩ := ih h
      exact ⟨t+1,s+1,by omega,by omega,p,g⟩
    have a : (log u v (n+1)).quiet.testBit i=true := by
      simp only [log,Nat.testBit_or,Bool.or_eq_true]
      exact q
    obtain ⟨s,d,g⟩ := quiet a
    exact ⟨0,s,by omega,d,has_lit l,g⟩

end Rule30.TrackSpool.Quotient.Field
