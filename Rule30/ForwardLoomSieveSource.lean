import Rule30.ForwardLoomSieveRounds
import Rule30.SparseTagDirectBound

/-! First mark and productive rejection for every pair of masks.
Even a separate deterministic one-pass reader at each length
needs at least 3^d states. -/
namespace Rule30.ForwardLoom.Sieve

def Accept (u v : Bits) (b : Bool) := b=true ∧ u.count true=v.count true
def beginAt (d : Nat) (u v : Bits) (b : Bool) := CTS.initial program (raw d u v b)
def writes (c : State) := c.tape.head?=some true ∧ program.rules c.phase≠[]

theorem shrink {c : State} (l : ¬CTS.halted c) (z : ¬writes c) :
    (CTS.next c).tape.length+1=c.tape.length := by
  rcases c with ⟨q,_|⟨b,w⟩⟩
  · exact False.elim (l rfl)
  cases b
  · rfl
  have e : program.rules q=[] := Classical.byContradiction fun h => z ⟨rfl,h⟩
  change (w++program.rules q).length+1=w.length+1
  rw [e,List.append_nil]

theorem Safe.recurs {c : State} (h : Safe c) (k : Nat) : ∃ i≥k,writes (At c i) := by
  apply Classical.byContradiction
  intro f
  have a (i : Nat) : (At c (k+i)).tape.length+i=(At c k).tape.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have z := shrink (h (k+i)).2 fun u => f ⟨_,by omega,u⟩
      rw [←Nat.add_assoc k i 1,plus c (k+i) 1,show ∀ y,At y 1=CTS.next y from fun _ => rfl]
      omega
  have e := a ((At c k).tape.length+1)
  omega

variable {d : Nat} {u v : Bits} {b : Bool}

theorem passAt {j : Nat} (l : j≤d) :
    Walk (stage (3^d) (2^d) true) (work d-work j) (stage (3^j) (2^j) true) ∧
      work j≤work d := by
  induction d with
  | zero =>
    rw [show j=0 by omega,Nat.sub_self]
    exact ⟨⟨rfl,by intro _ h;omega⟩,Nat.le_refl _⟩
  | succ d ih =>
    rcases Nat.lt_or_eq_of_le l with g|rfl
    · obtain ⟨f,r⟩ := ih (by omega)
      rw [work,show 8*3^(d+1)+12*2^(d+1)+24+work d-work j=
        8*3^(d+1)+12*2^(d+1)+24+(work d-work j) by omega,
        Nat.pow_succ',Nat.pow_succ']
      exact ⟨(reduce _ _).compose f,by omega⟩
    rw [Nat.sub_self]
    exact ⟨⟨rfl,by intro _ h;omega⟩,Nat.le_refl _⟩

theorem generatedAt (h : Fits d u v) (a : Accept u v b) {j : Nat} (l : j≤d) :
    Walk (beginAt d u v b) (size d+(work d-work j)) (stage (3^j) (2^j) true) := by
  have g := first h b
  rw [(totals h).2.2.mpr a.2,a.1] at g
  rw [a.1]
  exact g.compose (passAt l).1

theorem walk (h : Fits d u v) (a : Accept u v b) :
    Walk (beginAt d u v b) (index d) finish := by
  have g := generatedAt h a (j:=0) (by omega)
  rw [work,Nat.sub_zero] at g
  exact g.compose last

theorem denied (h : Fits d u v) (z : ¬Accept u v b) : Safe (beginAt d u v b) := by
  apply safe_back (first h b)
  cases b
  · exact blocked _ _
  exact reject (totals h).1 (totals h).2.1 fun e => z ⟨rfl,(totals h).2.2.mp e⟩

theorem source (h : Fits d u v) : Reaches (beginAt d u v b) ↔ Accept u v b := by
  constructor
  · rintro ⟨j,a⟩
    exact Classical.byContradiction fun z => (denied h z j).1 a
  intro a
  refine ⟨index d,?_⟩
  change Mark (At (beginAt d u v b) (index d))
  rw [(walk h a).1]
  exact mark

open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)

def left (u : Bits) := (true::u).flatMap unit
def right (d : Nat) (v : Bits) :=
  ((v.map (!·)).flatMap unit ++ tail (2^d)) ++ token (mode true)

theorem split (d : Nat) (u v : Bits) : raw d u v true=left u++right d v := by
  simp [raw,body,loose,left,right,List.flatMap_append,List.append_assoc]

theorem bound {S : Type} (c : Count S) (init : S) (step : S → Bool → S) (flag : S → Bool)
    (d : Nat) (ok : ∀ u v, Fits d u v →
      (flag ((raw d u v true).foldl step init)=true ↔ Reaches (beginAt d u v true))) :
    3^d≤c.size := by
  rw [show 3^d=width d+1 by unfold width;have := Nat.pow_pos (show 0<3 by decide) (n:=d);omega]
  apply SparseTag.boundaryBound c init step (fun i => !(flag i)) (width d) left (right d)
  intro u v a b
  have h : Fits d u v := ⟨a,b⟩
  have z := (ok u v h).trans (source h)
  rw [←split,Bool.not_eq_true',←Bool.not_eq_true,z,Accept]
  simp

theorem nonregular {L : Bits → Prop} (g : ∀ d u v, Fits d u v →
    (L (raw d u v true) ↔ Reaches (beginAt d u v true))) : ¬regular L := by
  rintro ⟨S,⟨c⟩,init,step,flag,a⟩
  have l := bound c init step flag c.size fun u v h => (a _).trans (g _ _ _ h)
  have z := Nat.lt_two_pow_self (n:=c.size)
  have e := Nat.pow_le_pow_left (show 2≤3 by decide) c.size
  omega

end Rule30.ForwardLoom.Sieve
