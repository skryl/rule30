import Rule30.WatchedSafe

/-!
Any of the sixteen two-input gates selects a report or permanent
suspension. The payload beyond the control and the two physical
operands remains arbitrary. This test applies at any live visit.
-/
namespace Rule30.Watched

theorem Match.later {x y n : Nat} (k : Nat) (h : Match x y (n+4*k)) :
    Match (word x k) (word y k) n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [succ,succ]
    rw [show n+4*(k+1)=n+4+4*k by omega] at h
    exact (ih h).next

theorem Match.restrict {x y n m : Nat} (h : Match x y n) (r : m≤n) : Match x y m :=
  fun i hi => h _ (by omega)

def quietFor (x : Nat) : Nat → Bool
  | 0 => true
  | n+1 => quietFor x n && !(mark (word x n))

theorem checks (x n : Nat) : quietFor x n=true ↔ live x n := by
  induction n with
  | zero => simp [quietFor,live]
  | succ n ih =>
    rw [quietFor,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · rintro ⟨e,a⟩ j hj
      by_cases eq : j=n
      · exact eq.symm ▸ a
      exact e _ (by omega)
    exact fun h => ⟨before h (by omega),h n (by omega)⟩

theorem Match.live {x y n : Nat} (k : Nat) (h : Match x y n) (r : 4*k≤n)
    (a : Watched.live x k) : Watched.live y k := by
  intro j hj
  exact ((h.restrict (show 4+4*j≤n by omega)).later j).mark.symm.trans (a j hj)

theorem Match.symm {x y n : Nat} (h : Match x y n) : Match y x n :=
  fun i hi => (h i hi).symm

theorem Match.same {x y n : Nat} (h : x%2^n=y) : Match x y n := h ▸ initial _ _

namespace Gates
abbrev Op := Fin 16

/-- The two operand positions are clear in every template. -/
def layout (g : Op) : Nat :=
  match g.val with
  | 0 => 0x52 | 1 => 0x3d22 | 2 => 0x10502 | 3 => 0x12fe6
  | 4 => 0xae2 | 5 => 0x187d | 6 => 0x3b45 | 7 => 0x254d
  | 8 => 0xe3fb5 | 9 => 0x2344d | 10 => 0x405bd | 11 => 0x40762
  | 12 => 0x209d5 | 13 => 0x736e6 | 14 => 0x1e2 | _ => 0xef

def load (g : Op) (a b : Bool) :=
  layout g ||| (a.toNat <<< 14) ||| (b.toNat <<< 15)
def result (g : Op) (a b : Bool) := g.val.testBit (a.toNat+2*b.toNat)
def present (x : Nat) (g : Op) (a b : Bool) := x%2^52=load g a b

private theorem table : ∀ g : Op, ∀ a b : Bool,
    let x := load g a b
    x.testBit 14=a ∧ x.testBit 15=b ∧
    (if result g a b then quietFor x 12=true ∧ mark (word x 12)=true
     else quietFor x 5=true ∧ Locked (word x 5)) := by unfold Locked;decide +kernel

theorem sites (g : Op) (a b : Bool) : row (load g a b) 16=a ∧ row (load g a b) 17=b :=
  ⟨(read _ 14).trans (table g a b).1,(read _ 15).trans (table g a b).2.1⟩

theorem apart (g : Op) (a b : Bool) (i : Int) (u : i≠16) (v : i≠17) :
    row (load g a b) i=row (layout g) i := by
  by_cases hi : 2≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
    have z (d : Bool) (n : Nat) (h : j≠n) : (d.toNat <<< n).testBit j=false := by
      cases d <;> simp [Nat.testBit_shiftLeft]
      intro hi
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [read,read,load,Nat.testBit_or,Nat.testBit_or,z _ _ (by omega),z _ _ (by omega),
      Bool.or_false,Bool.or_false]
  by_cases h : i=1
  · rw [h,row,row,edge,edge];simp [Nat.testBit_shiftLeft]
  rw [row,row,left _ _ (by omega),left _ _ (by omega)]

variable {g : Op} {a b : Bool} {x : Nat}

theorem hit (h : present x g a b) (e : result g a b=true) : first x 52 := by
  have z := (table g a b).2.2
  simp only [e,if_true] at z
  have m : Match (load g a b) x 52 := (Match.same h).symm
  rw [first_iff]
  exact ⟨12,rfl,m.live _ (by decide) ((checks _ _).mp z.1),
    ((m.restrict (show 4+4*12≤52 by decide)).later 12).mark.symm.trans z.2⟩

theorem sleep (h : present x g a b) (e : result g a b=false) :
    ¬ alarm.eventually (row x) := by
  have z := (table g a b).2.2
  simp only [e,if_false,Bool.false_eq_true] at z
  have m : Match (load g a b) x 52 := (Match.same h).symm
  refine suspended x 5 (m.live _ (by decide) ((checks _ _).mp z.1)) ?_
  unfold Locked
  rw [←((m.restrict (show 12+4*5≤52 by decide)).later 5).clip]
  exact z.2

theorem execute (h : present x g a b) :
    alarm.eventually (row x) ↔ result g a b=true := by
  cases e : result g a b
  · exact ⟨fun p => False.elim (sleep h e p),fun z => False.elim (Bool.false_ne_true z)⟩
  exact ⟨fun _ => rfl,fun _ => ⟨52,(hit h e).1⟩⟩

theorem launch {k w : Nat} (h : live w k) (p : present (word w k) g a b) :
    alarm.eventually (row w) ↔ result g a b=true := by
  rw [←execute p,←orbit h]
  constructor
  · rintro ⟨t,z⟩
    have lt : 4*k≤t := Nat.le_of_not_lt fun r => prior h t (by omega) z
    exact ⟨t-4*k,by rw [←run_add,Nat.add_sub_of_le lt];exact z⟩
  rintro ⟨t,z⟩
  exact ⟨4*k+t,by rw [run_add];exact z⟩

end Gates
end Rule30.Watched
