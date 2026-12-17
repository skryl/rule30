import Rule30.BobbinStationArrayMask

/-!
At the common storage tick the record vector distinguishes all words
of a fixed length, even when the original operands are held fixed.
The first differing command yields the rightmost differing record.
The coordinate values may depend on earlier commands.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Stream (wire)
open Flight (site)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def prefixOps (u : List Bool) := initialOps++(cell true++u.flatMap cell)
def records (m n k : Nat) (s : List Bool) (p q : Bool) :=
  fun i => image m n k s p q (address m n k s i)

variable (m n k : Nat) (p q : Bool) (u v w : List Bool) (d e : Bool)
variable {s t : List Bool}

theorem prefixCount : (prefixOps u).length*272=read u.length := by
  have a : (u.flatMap cell).length=5*u.length := by
    induction u with
    | nil => rfl
    | cons d u ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (cell d).length=5 by rfl]
      omega
  rw [prefixOps,List.length_append,Nat.add_mul,priorCount,List.length_append,
    show (cell true).length=5 by rfl,a,read,moment]
  omega

theorem prefixProgram :
    Input (row (u++v) p q) (wire (prefixOps u) (program (deck v))) true := by
  have a : deck (u++v)=u.flatMap cell++deck v := by
    induction u with
    | nil => rfl
    | cons d u ih => rw [List.cons_append,deck,ih,List.flatMap_cons,List.append_assoc]
  have h := entry (u++v) p q
  rw [code,a,←List.append_assoc (cell true),←List.append_assoc] at h
  rw [program,Stream.linked] at h
  exact h

theorem separated (ne : d≠e) :
    Rightmost (run (row (u++d::v) p q) (read u.length))
      (run (row (u++e::w) p q) (read u.length)) (-272) := by
  have a := selected v p q u d
  have b := selected w p q u e
  constructor
  · rw [(data a).1,(data b).1]
    cases d <;> cases e <;> first | contradiction | decide
  intro i hi
  by_cases gt : 0<i
  · have l := prefixProgram p q u (d::v)
    have r := prefixProgram p q u (e::w)
    apply earlier l r _ _ (by rw [prefixCount];exact Nat.le_refl _) i gt
    intro j hj
    rw [row,row,if_neg (by omega),if_neg (by omega)]
  rw [cell,Stream.wire] at a b
  have z := (a.block (i+271).toNat (by omega)).symm.trans
    (b.block (i+271).toNat (by omega))
  rwa [show (-271:Int)+↑(i+271).toNat=i by omega] at z

theorem stored (bound : depth (u++d::v)≤m) (len : v.length=w.length) (ne : d≠e) :
    records m n k (u++d::v) p q u.length≠records m n k (u++e::w) p q u.length := by
  have l : (u++d::v).length=(u++e::w).length := by simp [len]
  have eq : store (u++d::v)=store (u++e::w) := by rw [store,store,l]
  have y : depth (u++e::w)≤m := by unfold depth at *;rwa [←eq]
  have b := times (u++d::v) (i:=u.length) (by simp)
  have r := (separated p q u v w d e ne).after (store (u++d::v)-read u.length)
  rw [←run_add,←run_add,Nat.add_sub_of_le (by omega),
    show (-272:Int)+↑(store (u++d::v)-read u.length:Nat)=slot (u++d::v) u.length by
      unfold slot;omega] at r
  have h (z : List Bool) (a : depth z≤m) (lt : u.length<z.length) :
      records m n k z p q u.length=run (row z p q) (store z) (slot z u.length) := by
    exact seen m n k z p q a _ _ (by have := bounds z lt;omega)
  rw [h _ bound (by simp),h _ y (by simp),
    show slot (u++e::w) u.length=slot (u++d::v) u.length by rw [slot,slot,eq],←eq]
  exact r.1

theorem split (len : s.length=t.length) (ne : s≠t) :
    ∃ u v w d e, s=u++d::v ∧ t=u++e::w ∧ d≠e ∧ v.length=w.length := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases eq : a=b
      · subst b
        obtain ⟨u,v,w,d,e,h,l,g,r⟩ := ih len (by intro z;rw [z] at ne;contradiction)
        exact ⟨a::u,v,w,d,e,by rw [h];rfl,by rw [l];rfl,g,r⟩
      exact ⟨[],s,t,a,b,rfl,rfl,eq,len⟩

theorem capacity (bound : depth s≤m) (len : s.length=t.length)
    (eq : ∀ i<s.length, records m n k s p q i=records m n k t p q i) : s=t := by
  by_cases ne : s=t
  · exact ne
  obtain ⟨u,v,w,d,e,a,b,h,c⟩ := split len ne
  subst s t
  exact False.elim (stored m n k p q u v w d e bound c h (eq u.length (by simp)))

end Rule30.Quad.Command.BobbinStation.Bank.Array
