import Rule30.TrackPairReadBits

/-! Parallel application of each fixed rule. The only sum in the
implementation has length p.size, independent of the trial. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def pattern (r m n j : Nat) := r^j*rep (r^m) n
def rule (p : CTS.Program) (j : Nat) := p.rules ⟨j%p.size,Nat.mod_lt _ p.positive⟩

def fill (p : CTS.Program) (metric : Word → Nat) (r n x : Nat) :=
  total (fun j => metric (rule p j)*(x &&& pattern r p.size n j)) p.size

variable {s n m i j : Nat}

theorem markAt (u : 0<s) (h : j<m) (a : i<n) :
    (pattern (2^s) m n j).testBit (s*i)=decide (i%m=j) := by
  have b : s*j<s*m := Nat.mul_lt_mul_of_pos_left h u
  have c := Nat.one_lt_two_pow (by omega : s*m≠0)
  have q : i/m<n := Nat.lt_of_le_of_lt (Nat.div_le_self ..) a
  have t := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i (by omega : 0<m)) u
  have d : s*i=s*m*(i/m)+s*(i%m) := by rw [Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]
  rw [pattern,←Nat.pow_mul,←Nat.pow_mul,constant c,d,
    readCell (expand (Nat.pow_lt_pow_of_lt (by decide) b)) q t,Nat.testBit_two_pow]
  simp [Nat.mul_left_cancel_iff u,eq_comm]

theorem litBits (w : Word) (s : Nat) (u : 0<s) :
    small (2^s) (fun i => (symbol w i).toNat) w.length := by
  have h := Nat.one_lt_two_pow (Nat.ne_of_gt u)
  intro i _
  dsimp only
  cases symbol w i <;> simp <;> omega

theorem gate (w : Word) (u : 0<s) (h : j<m) :
    (poly (2^s) (fun i => (symbol w i).toNat) w.length &&& pattern (2^s) m w.length j)=
    poly (2^s) (fun i => if i%m=j then (symbol w i).toNat else 0) w.length := by
  let f := fun i => (symbol w i).toNat
  let t := pattern (2^s) m w.length j
  have g := Nat.one_lt_two_pow (Nat.ne_of_gt u)
  have a : small (2^s) f w.length := litBits w s u
  have b : (poly (2^s) f w.length &&& rep (2^s) w.length)=poly (2^s) f w.length := by
    rw [series g,mask a (expand g)]
    apply same
    intro i _
    dsimp only [f]
    cases symbol w i <;> decide
  have d : small (2^s) (fun i => (t.testBit (s*i)).toNat) w.length := by
    intro i _
    dsimp only
    cases t.testBit (s*i) <;> simp <;> omega
  change (poly (2^s) f w.length &&& t)=_
  rw [←b,Nat.and_assoc,Nat.and_comm (rep _ _) t,rake u,mask a d]
  apply same
  intro i l
  unfold t f
  rw [markAt u h l]
  by_cases e : i%m=j <;> cases symbol w i <;> simp [e]

theorem rows (r n m : Nat) (f : Nat → Nat → Nat) :
    total (fun j => poly r (f j) n) m=poly r (fun i => total (fun j => f j i) m) n := by
  induction m with
  | zero => simp only [totalZero,empty]
  | succ m ih =>
    rw [totalStep,ih,plus]
    exact same fun _ _ => (totalStep ..).symm

theorem one (p : CTS.Program) (metric : Word → Nat) (nil : metric []=0) (w : Word)
    (i : Nat) :
    total (fun j => metric (rule p j)*(if i%p.size=j then (symbol w i).toNat else 0)) p.size=
      metric (raw p w i) := by
  have h := Nat.mod_lt i p.positive
  have g : (fun j => metric (rule p j)*(if i%p.size=j then (symbol w i).toNat else 0))=
      (fun j => if i%p.size=j then metric (rule p (i%p.size))*(symbol w i).toNat else 0) := by
    funext j
    by_cases e : i%p.size=j <;> simp [e]
  rw [g,total,single,payload,if_pos h,Nat.one_pow,Nat.one_mul,rawAt]
  cases symbol w i <;> simp [nil,rule,Nat.mod_mod]

theorem filled (p : CTS.Program) (metric : Word → Nat) (nil : metric []=0) (w : Word)
    (l : w.length<s) (u : 1<s) :
    fill p metric (2^s) w.length (spread s w.length (bits w))=
      poly (2^s) (fun i => metric (raw p w i)) w.length := by
  rw [fill,spreadBits w l u]
  let f := fun j i => metric (rule p j)*(if i%p.size=j then (symbol w i).toNat else 0)
  have d : total (fun j => metric (rule p j)*
      (poly (2^s) (fun i => (symbol w i).toNat) w.length &&& pattern (2^s) p.size w.length j)) p.size=
      total (fun j => poly (2^s) (f j) w.length) p.size := by
    apply same
    intro j h
    rw [gate w (by omega) h,factor]
  rw [d,rows]
  exact same fun i _ => one p metric nil w i

end Rule30.TrackPairRead.Wide
