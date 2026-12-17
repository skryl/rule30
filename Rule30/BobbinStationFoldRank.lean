import Rule30.BobbinStationFoldMask

/-!
At the common storage tick the record vector distinguishes all words
of a fixed length, even when the original operands are held fixed.
The first differing command yields the rightmost differing record.
The coordinate values may depend on earlier commands.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Stream (wire)
open Flight (site)
open Array (address store read moment times bounds)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def prefixOps (u : List Bool) := initialOps++(cell true true++u.flatMap (cell false))
def records (m n k : Nat) (s : List Bool) (p q : Bool) :=
  fun i => image m n k s p q (address m n k s i)

variable (m n k : Nat) (p q : Bool) (u v w : List Bool) (d e : Bool)
variable {s t : List Bool}

theorem prefixCount : (prefixOps u).length*272=read u.length := by
  have a : (u.flatMap (cell false)).length=5*u.length := by
    induction u with
    | nil => rfl
    | cons d u ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (cell false d).length=5 by rfl]
      omega
  rw [prefixOps,List.length_append,Nat.add_mul,priorCount,List.length_append,
    show (cell true true).length=5 by rfl,a,Array.read,moment]
  omega

theorem prefixProgram :
    Input (row (u++v) p q) (wire (prefixOps u) (program (deck v))) true := by
  have a : deck (u++v)=u.flatMap (cell false)++deck v := by
    induction u with
    | nil => rfl
    | cons d u ih => rw [List.cons_append,deck,ih,List.flatMap_cons,List.append_assoc]
  have h := entry (u++v) p q
  rw [code,a,←List.append_assoc (cell true true),←List.append_assoc] at h
  rw [program,Stream.linked] at h
  exact h

theorem separated (ne : d≠e) :
    Rightmost (run (row (u++d::v) p q) (read u.length))
      (run (row (u++e::w) p q) (read u.length)) (-272) := by
  have a := selected v p q u d
  have b := selected w p q u e
  constructor
  · rw [(observed a).1,(observed b).1]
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

theorem stored (bound : Array.depth (u++d::v)≤m) (len : v.length=w.length) (ne : d≠e) :
    records m n k (u++d::v) p q u.length≠records m n k (u++e::w) p q u.length := by
  have l : (u++d::v).length=(u++e::w).length := by simp [len]
  have eq : store (u++d::v)=store (u++e::w) := by rw [store,store,l]
  have y : Array.depth (u++e::w)≤m := by unfold Array.depth at *;rwa [←eq]
  have b := times (u++d::v) (i:=u.length) (by simp)
  have r := (separated p q u v w d e ne).after (store (u++d::v)-read u.length)
  rw [←run_add,←run_add,Nat.add_sub_of_le (by omega),
    show (-272:Int)+↑(store (u++d::v)-read u.length:Nat)=Array.slot (u++d::v) u.length by
      unfold Array.slot;omega] at r
  have h (z : List Bool) (a : Array.depth z≤m) (lt : u.length<z.length) :
      records m n k z p q u.length=run (row z p q) (store z) (Array.slot z u.length) := by
    exact seen m n k z p q a _ _ (by have := bounds z lt;omega)
  rw [h _ bound (by simp),h _ y (by simp),
    show Array.slot (u++e::w) u.length=Array.slot (u++d::v) u.length by rw [Array.slot,Array.slot,eq],←eq]
  exact r.1

theorem capacity (bound : Array.depth s≤m) (len : s.length=t.length)
    (eq : ∀ i<s.length, records m n k s p q i=records m n k t p q i) : s=t := by
  by_cases ne : s=t
  · exact ne
  obtain ⟨u,v,w,d,e,a,b,h,c⟩ := Array.split len ne
  subst s t
  exact False.elim (stored m n k p q u v w d e bound c h (eq u.length (by simp)))


/-- Distinct simultaneous write masks give distinct later physical
data streams. At r = n all readings use one site, at coordinate 0. -/
theorem writable (s : List Bool) (a b : Nat → Bool) (r : Nat)
    (bound : Array.depth s≤m) (lt : k<r)
    (eq : ∀ i<s.length, compare m n k s p q a (Array.check m r i+272) (site m n r 0)=
      compare m n k s p q b (Array.check m r i+272) (site m n r 0)) :
    ∀ i<s.length, a i=b i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : a i=b i
    · exact e
    have w := Array.masks m n k s (image m n k s p q) a b hi e
      (fun j l => ih j l (by omega))
    have h := later m n k r s p q bound lt w 272
    simp only [show (-272:Int)+↑(272:Nat)=0 by decide] at h
    exact False.elim (h.1 (eq i hi))

end Rule30.Quad.Command.BobbinStation.Bank.Fold
