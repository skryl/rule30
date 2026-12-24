import Rule30.BobbinRelayRailTwinStageTurnGatedBundle

/-!
Parallel evaluation of a known inverse trace. The low bit of the XOR
fold is the entering site. Later bits are the same site after scans.
The hard cap limits a single certificate window, never a register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

private theorem shiftXor (x y d : Nat) :
    (x ^^^ y) <<< d=(x <<< d) ^^^ (y <<< d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft]
  cases decide (i≥d) <;> simp

def foldXor (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => let z := foldXor x k; z ^^^ (z <<< (2^k))

theorem solve (x k : Nat) :
    foldXor x k ^^^ (foldXor x k <<< 1)=x ^^^ (x <<< (2^k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := foldXor x k
    have mix : (a ^^^ (a <<< (2^k))) ^^^ ((a ^^^ (a <<< (2^k))) <<< 1)=
        (a ^^^ (a <<< 1)) ^^^ ((a ^^^ (a <<< 1)) <<< (2^k)) := by
      rw [shiftXor,shiftXor,←Nat.shiftLeft_add,←Nat.shiftLeft_add,Nat.add_comm (2^k)]
      rw [Nat.xor_assoc,Nat.xor_assoc,
        ←Nat.xor_assoc (a <<< (2^k)),Nat.xor_comm (a <<< (2^k)) (a <<< 1),Nat.xor_assoc]
    change a ^^^ (a <<< 1)=_ at ih
    rw [foldXor,mix,ih,shiftXor,←Nat.shiftLeft_add,Nat.pow_succ,Nat.mul_two]
    rw [Nat.xor_assoc,←Nat.xor_assoc (x <<< (2^k)),Nat.xor_self,Nat.zero_xor]

def plane (f : Carry → Bool) : Trace → Nat
  | [] => 0
  | q::qs => (f q).toNat ||| (plane f qs <<< 1)

private theorem bitAt (f : Carry → Bool) (t : Trace)
    (i : Nat) (l : i<t.length) :
    (plane f t).testBit i=f (t[i]?.getD cold) := by
  induction t generalizing i with
  | nil => simp at l
  | cons q t ih =>
    cases i with
    | zero =>
      rw [plane,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp only [List.getElem?_cons_zero,Option.getD_some]
      cases f q <;> simp
    | succ i =>
      have e : (f q).toNat.testBit (i+1)=false := by
        cases f q <;> simp [Bool.toNat,Nat.testBit_succ]
      rw [plane,Nat.testBit_or,e,Nat.testBit_shiftLeft]
      simp [ih i (by simpa using l)]

theorem atIndex (x : Tape) (n d i : Nat) (l : i<d) :
    (trace x n d)[i]?.getD cold=state (passes x i) n := by
  induction d generalizing i x with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [trace,List.getElem?_cons_succ,ih _ _ (by omega)]
      rw [show i+1=1+i by omega,passes_add x 1 i]
      rfl

theorem planeAt (x : Tape) (n d i : Nat) (l : i<d) (f : Carry → Bool) :
    (plane f (trace x n d)).testBit i=f (state (passes x i) n) := by
  rw [bitAt _ _ _ (by rw [size];exact l),atIndex x n d i l]

structure View where
  d : Nat
  o : Nat
  h : Nat
  candidates : Nat

def image (t : Trace) : View := ⟨t.length,plane opened t,plane Carry.bit t,full⟩

structure Valid (x : Tape) (n : Nat) (p : View) : Prop where
  openedAt : ∀k<p.d, p.o.testBit k=(state (passes x k) n).opened
  hotAt : ∀k<p.d, p.h.testBit k=(state (passes x k) n).bit
  tail : p.candidates.testBit (encode (trace (passes x p.d) n 4))=true

variable {x : Tape} {n : Nat} {p : View} {t : Trace}

theorem begin (h : At x n t) : Valid x n (image t) := by
  constructor
  · intro k l
    exact (congrArg (fun u => (plane opened u).testBit k) h.symm).trans (planeAt x n _ k l _)
  · intro k l
    exact (congrArg (fun u => (plane Carry.bit u).testBit k) h.symm).trans (planeAt x n _ k l _)
  exact full_ok (size _ _ _)

def matchesTrace (p : View) (t : Trace) :=
  decide (t.length≤p.d) &&
  (p.o % (2^t.length) == plane opened t % (2^t.length)) &&
  (p.h % (2^t.length) == plane Carry.bit t % (2^t.length))

theorem Valid.finish (h : Valid x n p) (m : matchesTrace p t=true) : At x n t := by
  simp only [matchesTrace,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
  obtain ⟨⟨u,v⟩,w⟩ := m
  have check (f : Carry → Bool) (a : Nat) (z : a % 2^t.length=plane f t % 2^t.length)
      (k : Nat) (l : k<t.length) : a.testBit k=f (t[k]?.getD cold) := by
    have e := congrArg (fun v : Nat => v.testBit k) z
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,bitAt _ _ _ l] using e
  apply List.ext_getElem
  · rw [size]
  intro k l g
  have e := check _ _ v k g
  have d := check _ _ w k g
  rw [h.openedAt k (by omega),List.getElem?_eq_getElem g] at e
  rw [h.hotAt k (by omega),List.getElem?_eq_getElem g] at d
  have z := atIndex x n t.length k g
  rw [List.getElem?_eq_getElem l] at z
  simp only [Option.getD_some] at z e d
  rw [z]
  generalize state (passes x k) n=q at *
  generalize t[k]=r at *
  cases q <;> cases r <;> first | rfl | contradiction

def history (o : Nat) (b : Bool) := foldXor (b.toNat ^^^ (o <<< 1)) 10

private theorem origin (o : Nat) (b : Bool) : (history o b).testBit 0=b := by
  have h := congrArg (fun x : Nat => x.testBit 0) (solve (b.toNat ^^^ (o <<< 1)) 10)
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft,show decide (0≥1)=false by decide,
    show decide (0≥2^10)=false by decide,Bool.false_and,Bool.xor_false] at h
  exact h.trans (by cases b <;> rfl)

private theorem rise (o : Nat) (b : Bool) (k : Nat) (l : k+1<1024) :
    (history o b).testBit (k+1)=((history o b).testBit k ^^ o.testBit k) := by
  have h := congrArg (fun x : Nat => x.testBit (k+1)) (solve (b.toNat ^^^ (o <<< 1)) 10)
  have e : b.toNat.testBit (k+1)=false := by cases b <;> simp [Bool.toNat,Nat.testBit_succ]
  have v : decide (k+1≥2^10)=false := decide_eq_false (by omega)
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft,e,v,decide_eq_true (show k+1≥1 by omega),
    Bool.false_and,Bool.true_and,Bool.xor_false,Bool.false_xor,Nat.add_sub_cancel] at h
  change ((history o b).testBit (k+1) ^^ (history o b).testBit k)=o.testBit k at h
  rw [←h]
  cases (history o b).testBit k <;> cases (history o b).testBit (k+1) <;> rfl

theorem Valid.scans (h : Valid x n p) (l : p.d<1024) (k : Nat) (u : k≤p.d) :
    (history p.o (x n)).testBit k=passes x k n := by
  induction k with
  | zero => exact origin _ _
  | succ k ih =>
    rw [rise _ _ k (by omega),ih (by omega),h.openedAt k (by omega)]
    exact (RingScan.signal _ _).1.symm

def move (p : View) (b : Bool) : View :=
  let z := history p.o b
  let t := (z >>> 1) % (2^p.d)
  ⟨p.d,t ||| p.h,t,route p.candidates (z.testBit p.d)⟩

theorem Valid.move (h : Valid x n p) (l : p.d<1024) : Valid x (n+1) (Bundle.move p (x n)) := by
  let a := history p.o (x n)
  let m := (a >>> 1) % (2^p.d)
  have e (k : Nat) (u : k<p.d) : m.testBit k=(state (passes x k) (n+1)).bit := by
    rw [show m=(a >>> 1) % (2^p.d) from rfl,Nat.testBit_mod_two_pow,
       decide_eq_true u,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm 1]
    exact h.scans l (k+1) u
  constructor
  · intro k u
    change (m ||| p.h).testBit k=_
    rw [Nat.testBit_or,e k u,h.hotAt k u]
    exact (RingScan.signal _ _).2.symm
  · exact e
  change (route p.candidates (a.testBit p.d)).testBit (encode (trace (passes x p.d) (n+1) 4))=true
  have t : a.testBit p.d=passes x p.d n := h.scans l _ (Nat.le_refl _)
  rw [t,Profile.one]
  exact route_ok (size _ _ _) h.tail _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
