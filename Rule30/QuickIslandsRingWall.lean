import Rule30.QuickIslandsRingField

/-! A 48-cell shift compensates eleven temporal phases after
the first 296 columns. An arbitrary earlier boundary pair reaches
the same repeating background within another 144 cells. -/
namespace Rule30.Quick.Islands.Ring
open Decade (Rail Pair pairs pull rewind Schedule)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem skew (t i : Nat) : field (t+11) (i+48+296)=field t (i+296) := by
  induction i generalizing t with
  | zero =>
    have p : column (0+48+296)=(113626,36163) := by decide +kernel
    have q : column (0+296)=(63159,86225) := by decide +kernel
    simp only [field,p,q]
    have a : ∀ d : Fin 17,
        ((113626:Nat).testBit ((d.val+11)%17),(36163:Nat).testBit ((d.val+11)%17))=
          ((63159:Nat).testBit d.val,(86225:Nat).testBit d.val) := by decide +kernel
    have b := a ⟨t%17,by omega⟩
    simp only [show (t%17+11)%17=(t+11)%17 by omega] at b
    exact b
  | succ i ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.succ_add i 296,backward,backward t (i+296),ih,
      ground,show t+11+1=t+1+11 by omega,ih]
    rfl

theorem many (k t i : Nat) :
    field (t+11*k) (i+48*k+296)=field t (i+296) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc i,skew,ih]

def background (i : Nat) := ground 1 (i+296)

theorem periodic (i : Nat) : background (i+816)=background i :=
  congrArg Prod.fst (many 17 1 i)

theorem read_mod (i : Nat) : background (i%816)=background i := by
  by_cases h : i<816
  · rw [Nat.mod_eq_of_lt h]
  rw [show i%816=(i-816)%816 by omega,read_mod (i-816),
    ←periodic,show i-816+816=i by omega]
termination_by i

private theorem merge : ∀ c b : Bool,pairs background (c,b) 8=field 0 (8+296) := by
  decide +kernel

def Aligned (r : Rail) (a : Nat) := ∀ i,r (i+a)=background i

theorem Aligned.back {r : Rail} {a : Nat} (h : Aligned r a) (p : Pair) :
    Aligned (pull r p) (a+144) := by
  have u (j : Nat) : pairs r p (j+a)=pairs background (pairs r p a) j := by
    induction j with
    | zero => rw [Nat.zero_add];rfl
    | succ j ih => rw [Nat.succ_add,pairs,ih,h];rfl
  have g (j : Nat) : pairs r p (j+8+a)=field 0 (j+8+296) := by
    induction j with
    | zero =>
      rw [Nat.zero_add,u]
      exact merge (pairs r p a).1 (pairs r p a).2
    | succ j ih =>
      rw [Nat.succ_add j 8,Nat.succ_add (j+8) a,Nat.succ_add (j+8) 296]
      rw [pairs,ih,h,backward 0 (j+8+296)]
      rfl
  intro i
  have e := g (i+136)
  rw [show i+136+8+a=i+(a+144) by omega,show i+136+8+296=i+144+296 by omega] at e
  have q : field 0 (i+144+296)=field 1 (i+296) := many 3 1 i
  exact congrArg Prod.fst (e.trans q)

theorem Aligned.extend {r : Rail} {a : Nat} (h : Aligned r a) (f : Schedule)
    (t n : Nat) : Aligned (rewind r f t n) (a+144*n) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [rewind,Nat.mul_succ,←Nat.add_assoc]
    exact (ih _).back _

theorem aligned : Aligned terminal 3608 :=
  Aligned.extend (r:=ground 1) (a:=296) (fun _ => rfl) drive 0 23

end Rule30.Quick.Islands.Ring
