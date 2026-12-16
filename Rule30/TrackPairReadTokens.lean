import Rule30.TrackPairReadFold

/-! The positioned chunks are exactly the one-pass cyclic production.
Each chunk depends only on the bit and its index modulo table size. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {p : CTS.Program} {n r : Nat} {f g : Nat → Nat}

def symbol (w : Word) (i : Nat) := w[i]?.getD false
def chunks (p : CTS.Program) (a : Fin p.size) (w : Word) (i : Nat) :=
  TrackPairRead.output p ⟨(a.val+i)%p.size,Nat.mod_lt _ p.positive⟩ (symbol w i)
def lengths (c : Nat → Word) (i : Nat) := (c i).length
def codes (c : Nat → Word) (i : Nat) := body (c i)

theorem byte (w : Word) : body w<8^w.length := by
  have t := Queue.bounded w
  rw [Nat.pow_mul,show 2^3=8 by decide] at t
  exact t

theorem literal (w : Word) :
    body w=poly 8 (fun i => 4+2*(symbol w i).toNat) w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [body,ih,List.length_cons,poly]
    simp [symbol]

theorem foldHead (r : Nat) (f g : Nat → Nat) (n : Nat) :
    folded r f g (n+1)=g 0+r^(f 0)*folded r (fun i => f (i+1)) (fun i => g (i+1)) n := by
  rw [folded,totalHead,totalZero,Nat.pow_zero,Nat.one_mul]
  congr 1
  unfold folded total
  rw [factor]
  apply same
  intro i _
  rw [poly,Nat.one_mul,Nat.pow_add,Nat.mul_assoc]

theorem move (p : CTS.Program) (a : Fin p.size) (b : Bool) (w : Word) :
    (fun i => chunks p a (b::w) (i+1))=chunks p (rotate (p:=p) a) w := by
  funext i
  simp only [chunks,symbol,rotate,List.getElem?_cons_succ,Nat.mod_add_mod]
  simp only [show a.val+(i+1)=a.val+1+i by omega]

theorem chunksAt (p : CTS.Program) (a : Fin p.size) (b : Bool) (w : Word) :
    chunks p a (b::w) 0=TrackPairRead.output p a b := by
  simp [chunks,symbol,Nat.mod_eq_of_lt a.isLt]

theorem count (p : CTS.Program) (a : Fin p.size) (w : Word) :
    (emits p a w).length=total (lengths (chunks p a w)) w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [emits,List.length_append,ih,List.length_cons,totalHead,←chunksAt p a b w]
    have m := move p a b w
    rw [←m]
    rfl

theorem encode (p : CTS.Program) (a : Fin p.size) (w : Word) :
    body (emits p a w)=folded 8 (lengths (chunks p a w)) (codes (chunks p a w)) w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [emits,Queue.append,ih,List.length_cons,foldHead,Nat.pow_mul,
      show 2^3=8 by decide,←chunksAt p a b w,←move p a b w]
    rfl

def raw (p : CTS.Program) (w : Word) := chunks p ⟨0,p.positive⟩ w

theorem rawAt (p : CTS.Program) (w : Word) (i : Nat) :
    raw p w i=if symbol w i then p.rules ⟨i%p.size,Nat.mod_lt _ p.positive⟩ else [] := by
  simp [raw,chunks,TrackPairRead.output]

theorem compiled (p : CTS.Program) (w : Word) (s : Nat)
    (u : 0<w.length) (d : 16≤2^(s+1)) (t : w.length<2^s)
    (k : 8^w.length≤2^(s+1)-8) (l : (written p w).length≤w.length) :
    let r := (2^(s+1))^w.length
    compact s w.length (poly r (lengths (raw p w)) w.length) (poly r (codes (raw p w)) w.length)=
    body (written p w) := by
  unfold written at l ⊢
  rw [encode]
  rw [count] at l
  exact output u d t k l (fun i _ => byte _)

end Rule30.TrackPairRead.Wide
