import Rule30.WatchHeadCanalStemField

/-! The shape is a fixed parameter of the raw reader. The bits
are all on the row. Consecutive pairs can be extended arbitrarily
before a final run of zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)

def pairs : Nat → Word
  | 0 => []
  | k+1 => false::true::pairs k

def data (k z : Nat) := pairs (k+1) ++ List.replicate z false

def prog (p : Nat) (v : Word) : CTS.Program := ⟨4,by decide,fun i => match i.val with
  | 1 => true::pairs p
  | 2 => v
  | _ => []⟩

def goal (p : Nat) (v : Word) : Plan.Target := ⟨prog p v,⟨3,by change 3<4;decide⟩,v.length+(pairs p).length+2,by omega,by
  intro i
  change (match i.val with
    | 1 => true::pairs p
    | 2 => v
    | _ => ([] : Word)).length ≤ _
  split <;> (try simp) <;> omega⟩

def source (p : Nat) (v : Word) (a b c : Bool) := CTS.initial (prog p v) [a,b,c]
def current (p : Nat) (v : Word) (a b c : Bool) (j : Nat) := iterateSource CTS.next (source p v a b c) j
def marked (p : Nat) (v : Word) (a b c : Bool) := Halts CTS.next (goal p v).marked (source p v a b c)

def onThree (p : Nat) (v w : Word) : CTS.Config (prog p v) := ⟨⟨3,by change 3<4;decide⟩,w⟩

variable (k z : Nat)

theorem length : (pairs k).length=2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs,ih];omega

theorem size : (data k z).length=2*k+2+z := by
  simp [data,length,Nat.mul_add]

theorem raw (p : Nat) (v : Word) : Fast.raw (prog p v)=true::(pairs p++v) := by
  change ([[],true::pairs p,v,[]] : List Word).flatten=_
  simp

theorem shape (p : Nat) (v : Word) : Fast.shape (prog p v)=[0,2*p+1,v.length,0] := by
  change [0,(true::pairs p).length,v.length,0]=_
  rw [List.length_cons,length]

theorem splice (p : Nat) : pairs p++data k z=data (p+k) z := by
  induction p with
  | zero => simp [pairs]
  | succ p h =>
    rw [pairs,List.cons_append,List.cons_append,h,Nat.succ_add]
    rfl

private theorem atPair (i : Nat) (h : i<(pairs k).length) :
    (pairs k)[i]=decide (i%2=1) := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [pairs,List.getElem_cons_succ]
        rw [ih,show (i+1+1)%2=i%2 by omega]

theorem loadedAt (i : Nat) (h : i<(true::data k z).length) :
    (true::data k z)[i]=field k true (i+1) := by
  cases i with
  | zero => simp [field]
  | succ i =>
    rw [List.getElem_cons_succ]
    unfold data
    by_cases q : i<(pairs (k+1)).length
    · rw [List.getElem_append_left q,atPair]
      rw [length] at q
      apply Bool.eq_iff_iff.mpr
      simp [field,Bool.toNat]
      omega
    rw [List.getElem_append_right (Nat.le_of_not_lt q),List.getElem_replicate]
    rw [length] at q
    apply Bool.eq_iff_iff.mpr
    simp [field,Bool.toNat]
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
