import Rule30.CompassBellApertureSevenSoundReception

/-! Verify a sequence of finite prefix masks on a Canal station.
Each transition admits both values at the first unobserved site.
An optional assumption on the initial synchronization pass only
requires closure for the rows on which the pair has not fired. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Plan.Packed (pack join)

def prefixAt (x : Row) (w : Nat) := Plan.Packed.pack (fun i => x (1+↑i)) w

theorem bound (x : Row) (w : Nat) : prefixAt x w<2^w := Plan.Packed.pack_lt _ _

theorem read (x : Row) {w i : Nat} (l : i<w) :
    (prefixAt x w).testBit i=x (1+↑i) := by
  rw [prefixAt,Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and]

def drive (w t z : Nat) (b : Bool) :=
  Packet.evolve (join 1 1 (Canal.clock t).toNat (join 1 w z b.toNat)) 1%2^w

private theorem cell (x : Row) (j : Int) : Packet.Has x j 1 (x j).toNat := by
  intro i h
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {t w : Nat}

theorem follows (l : Lower x 0 t) :
    prefixAt (step x) w=drive w t (prefixAt x w) (x (1+↑w)) := by
  have h := cell x 0
  rw [l.current] at h
  have a : Packet.Has x 1 w (prefixAt x w) := fun _ h => read x h
  have e := (h.append (a.append (cell x _))).after (m:=w) 1 (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : i<w
  · rw [read _ p,drive,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]
    exact (e i p).symm
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show drive w t _ _<2^w from Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.pow_le_pow_right (by decide) (by omega)))]

def dark (t z : Nat) := Canal.clock t || !z.testBit 0

theorem dark_iff (l : Lower x 0 t) (p : 0<w) :
    dark t (prefixAt x w)=true ↔ ¬Canal.hit x 0 := by
  rw [dark,read x p,Canal.hit,l.current]
  simp only [Int.natCast_zero,Int.add_zero,Int.zero_add]
  cases Canal.clock t <;> cases x 1 <;> decide

def Checks (q : Bool) (w : Nat) : Nat → Nat → List Nat → Prop
  | _,_,[] => True
  | t,M,N::L =>
    (∀z : Fin (2^w),M.testBit z.val=true →
      (q=true → dark t z.val=true) →
      dark t z.val=true ∧ ∀b : Bool,N.testBit (drive w t z.val b)=true) ∧
    Checks q w (t+1) N L

def compile (q : Bool) (w : Nat) : Nat → Nat → List Nat → Bool
  | _,_,[] => true
  | t,M,N::L =>
    (List.range (2^w)).all (fun z =>
      !(M.testBit z) || (q && !(dark t z)) ||
        (dark t z && N.testBit (drive w t z false) && N.testBit (drive w t z true))) &&
    compile q w (t+1) N L

theorem verified {q : Bool} {M : Nat} {L : List Nat} (s : compile q w t M L=true) :
    Checks q w t M L := by
  induction L generalizing t M with
  | nil => trivial
  | cons N L ih =>
    rw [compile,Bool.and_eq_true,List.all_eq_true] at s
    rw [Checks]
    refine ⟨?_,ih s.2⟩
    intro z a h
    have f := s.1 z.val (List.mem_range.mpr z.isLt)
    rw [a,Bool.not_true,Bool.false_or,Bool.or_eq_true] at f
    rcases f with u|u
    · rw [Bool.and_eq_true,Bool.not_eq_true'] at u
      exact False.elim (Bool.false_ne_true (u.2.symm.trans (h u.1)))
    rw [Bool.and_eq_true,Bool.and_eq_true] at u
    exact ⟨u.1.1,fun b => by cases b;exact u.1.2;exact u.2⟩

def Member (x : Row) (w M : Nat) := M.testBit (prefixAt x w)=true

theorem transfer {q : Bool} {M : Nat} {L : List Nat} (p : 0<w)
    (s : Checks q w t M L) (h : Lower x 0 t) (b : Member x w M)
    (g : q=true → Quiet x L.length) :
    Canal.trace x 0 t L.length ∧ Member (run x L.length) w (L.getLastD M) := by
  induction L generalizing M x t with
  | nil => exact ⟨⟨fun i hi => by simp at hi,h⟩,b⟩
  | cons N L ih =>
    rw [Checks] at s
    have z := s.1 ⟨_,bound x w⟩ b (fun e => (dark_iff h p).mpr
      (fun d => g e 0 (by simp) ((Canal.atZero _).mpr d)))
    have u := (dark_iff h p).mp z.1
    have k : Member (step x) w N := by rw [Member,follows h];exact z.2 _
    obtain ⟨⟨r,f⟩,o⟩ := ih s.2 (h.next u) k (by
      intro e i v
      have a := g e (1+i) (by simp;omega)
      rw [run_add] at a
      exact a)
    rw [List.length_cons,show L.length+1=1+L.length by omega,
      show (N::L).getLastD M=L.getLastD N by cases L <;> rfl]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i l
      cases i with
      | zero => exact ⟨h,u⟩
      | succ j =>
        rw [show j+1=1+j by omega,run_add,←Nat.add_assoc]
        exact r _ (by omega)
    · rw [run_add,←Nat.add_assoc];exact f
    rw [run_add];exact o

end Rule30.Watched.Control.Seven.Edge.Sound.Port
