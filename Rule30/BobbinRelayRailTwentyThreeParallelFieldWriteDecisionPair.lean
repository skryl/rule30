import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteDecisionRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
For any fixed truth table, its complement is a second ordinary
execution. The two polarity settings differ in exactly one site
at the contact date, for every input and every continuation.
-/

namespace Field.Write.Decision
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}

variable {a : Key} {v : Shape} {f : Table}

def opposite (f : Table) : Table := fun v => !(f v)

theorem same (f : Table) : (encode (opposite f)).1=(encode f).1 := by
  unfold encode
  simp only [opposite]
  cases f .zero <;> cases f .one <;> cases f .many <;> rfl

theorem pair (hn : 2≤n) (h : Running x n i c) (e : ∀j<n,x j=y j)
    (p : drop x n=load f s) (q : drop y n=load (opposite f) s) :
    steps y 16=assign x n (!(f (classify (2*i+c.toNat)))) := by
  have g := Machine.Fixed.localState hn h e
  have l : ∀j<n+14,x j=y j := by
    intro r hr
    by_cases v : r<n
    · exact e r v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤r)
    change drop x n j=drop y n j
    rw [p,q,load,load,same,material,material]
    simp only [Rec.concat,if_pos (by omega : j<14)]
  obtain ⟨_,u,t⟩ := dispatch hn h p
  obtain ⟨_,w,r⟩ := dispatch hn g q
  funext j
  by_cases m : j<n+14
  · rw [assign,RingScan.replace,if_neg (by omega),Machine.Fixed.tickSame l 16 j m]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+14≤j)
  by_cases b : i<17
  · rw [assign,RingScan.replace,w i b,u i b,opposite]
    simp only [show (n+14+i=n+14)=(i=0) by simp]
    exact (Resolve.setup _ _ ⟨i,b⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 17≤i)
  rw [assign,RingScan.replace,if_neg (by omega),←Nat.add_assoc]
  exact congrFun (r.trans t.symm) k

theorem different (hn : 2≤n) (h : Running x n i c) (e : ∀j<n,x j=y j)
    (p : drop x n=load f s) (q : drop y n=load (opposite f) s) (r : Nat) :
    steps x 16 r≠steps y 16 r ↔ r=n+14 := by
  rw [pair hn h e p q,assign,RingScan.replace]
  split
  · subst r
    rw [pin hn h p]
    simp
  simp_all only [ne_eq,not_true_eq_false]

end Field.Write.Decision

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
