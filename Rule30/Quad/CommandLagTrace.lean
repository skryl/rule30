import Rule30.Quad.CommandLag

/-!
Raw site 7 data drives consecutive enabled gates on the ordinary
register. A single disturbance at any one of forty increasing
addresses moves the first report to the selected earlier visit.
-/
namespace Rule30.Quad.Command.Lag
open Compact (Suffix)
open Fresh (assign)

variable {y : Row} {a k n : Nat}

theorem same (k : Nat) : current P k=P := by
  induction k with
  | zero => rfl
  | succ k ih => rw [current,ih];rfl

def FreshData (y : Row) (k : Nat) :=
  (∀ i<k, prior y i=true ∧ data y i=true ∧ result y i=true) ∧
  prior y k=true ∧ data y k=false ∧ result y k=false ∧ prior y (k+1)=false

theorem trace (h : Input y P.wire true) (s : Suffix y 1 a)
    (z : traceBits a (k+1)=2^k-1) : FreshData y k := by
  induction k generalizing a y with
  | zero =>
    rw [traceStep,traceBits] at z
    have d : data y 0=false := by
      have w : (a.testBit 6).toNat=0 := by omega
      change y 7=false
      rw [show y 7=a.testBit 6 from (s 6).symm]
      simpa using w
    have r : result y 0=false := by
      rw [(computer h 0).1,starts h,d]
      rfl
    exact ⟨fun i hi => by omega,starts h,d,r,(computer h 0).2.trans r⟩
  | succ k ih =>
    rw [traceStep,Nat.pow_succ] at z
    have gt : 0<(2:Nat)^k := Nat.pow_pos (by decide)
    have e : a.testBit 6=true := by
      cases f : a.testBit 6
      · rw [f] at z;simp at z;omega
      rfl
    rw [e] at z
    have d : data y 0=true := (s 6).symm.trans e
    have r : result y 0=true := by
      rw [(computer h 0).1,starts h,d]
      rfl
    have l := h
    rw [P.begin] at l
    have z' : traceBits (fast .imply a) (k+1)=2^k-1 := by simp at z;omega
    have b := ih (y:=run y 272) (by
      have w := (instruction h).2
      change Input (run y 272) P.wire (apply .imply true (y 7)) at w
      rw [show y 7=true from d] at w
      exact w) (l.fast s) z'
    rcases b with ⟨t,b⟩
    constructor
    · intro i hi
      cases i with
      | zero => exact ⟨starts h,d,r⟩
      | succ i =>
        have u := t i (by omega)
        simp only [prior,data,result,←run_add,Nat.succ_mul] at u ⊢
        rw [←Nat.add_assoc,Nat.add_comm 272 (i*272)] at u
        exact u
    simp only [prior,data,result,←run_add,Nat.succ_mul] at b ⊢
    rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_comm 272 (k*272)] at b
    exact b

def First (y : Row) (k : Nat) :=
  (watch .imply false).fires (run y (k*272)) ∧
  ∀ t<k*272, ¬(watch .imply false).fires (run y t)

theorem FreshData.first (w : FreshData y k) (h : Input y P.wire true) :
    First y (k+1) := by
  constructor
  · rw [timed h]
    exact ⟨k+1,rfl,by rw [same];rfl,w.2.2.2.2⟩
  intro t ht e
  obtain ⟨i,eq,_,r⟩ := (timed h _ _ _).mp e
  by_cases g : i=k
  · rw [g,w.2.1] at r
    contradiction
  rw [(w.1 i (by omega)).1] at r
  contradiction

theorem ordinary : FreshData x 88 ∧ First x 89 := by
  have h := prepared P true 19
  have a := trace h (suffix _ _ _) initial_bits
  exact ⟨a,a.first h⟩

theorem startData : Input start P.wire true ∧ Suffix start 1 store := by
  have h := prepared P true 19
  have a := continuing h 15
  have r := (ordinary.1.1 15 (by decide)).1
  change prior (seed P true 19) 15=true at r
  rw [same,r] at a
  exact ⟨a,whole h (suffix _ _ _) 15⟩

def altered (n : Nat) := assign start (address n) false

theorem flip (lt : n<40) : start (address n)=true ∧
    Input (altered n) P.wire true ∧ Suffix (altered n) 1 (modified n) := by
  obtain ⟨h,s⟩ := startData
  obtain ⟨lo,_,_,a⟩ := located ⟨n,lt⟩
  have low : 42≤address n := Nat.le_trans (Nat.le_add_right _ _) lo
  have e : (1:Int)+↑(address n-1:Nat)=address n := by omega
  have hi := s (address n-1)
  rw [e,a] at hi
  refine ⟨hi.symm,?_,?_⟩
  · apply make
    · intro i
      rw [altered,assign,if_neg (by omega)]
      exact h.left i
    · rw [altered,assign,if_neg (by omega),h.data]
    intro j l r
    rw [altered,assign,if_neg (by omega),show j=1+↑(j-1).toNat by omega,
      h.digits (by omega),if_neg (by omega)]
  intro i
  rw [modified,Nat.testBit_xor,Nat.testBit_two_pow,altered,assign]
  by_cases b : i=address n-1
  · subst i
    rw [a,e,if_pos rfl,decide_eq_true rfl]
    rfl
  rw [decide_eq_false (by omega),Bool.xor_false,s,if_neg (by omega)]

theorem disturbed (lt : n<40) :
    FreshData (altered n) (n+1) ∧ First (altered n) (n+2) := by
  obtain ⟨_,h,s⟩ := flip lt
  have a := trace (k:=n+1) h s (values _ lt)
  exact ⟨a,a.first h⟩

theorem delayed (lt : n<40) :
    11<address n ∧ start (address n)=true ∧
    (∀ i, altered n i≠start i ↔ i=↑(address n)) ∧
    (∀ i<n+1, data start i=true ∧ data (altered n) i=true) ∧
    data start (n+1)=true ∧ data (altered n) (n+1)=false ∧
    result start (n+1)=true ∧ result (altered n) (n+1)=false ∧
    First (altered n) (n+2) := by
  obtain ⟨lo,_,_,_⟩ := located ⟨n,lt⟩
  have low : 42≤address n := Nat.le_trans (Nat.le_add_right _ _) lo
  have a := (flip lt).1
  obtain ⟨b,c⟩ := disturbed lt
  have ordinary' (j : Nat) (hj : j≤n+1) : data start j=true ∧ result start j=true := by
    have u := (ordinary.1.1 (15+j) (by omega)).2
    simpa only [data,result,start,←run_add,Nat.add_mul,Nat.add_assoc] using u
  have z := ordinary' (n+1) (Nat.le_refl _)
  refine ⟨by omega,a,?_,fun i hi => ⟨(ordinary' i (by omega)).1,(b.1 i hi).2.1⟩,
    z.1,b.2.2.1,z.2,b.2.2.2.1,c⟩
  intro i
  by_cases eq : i=(address n:Int)
  · subst i
    simp [altered,assign,a]
  simp [altered,assign,eq]

end Rule30.Quad.Command.Lag
