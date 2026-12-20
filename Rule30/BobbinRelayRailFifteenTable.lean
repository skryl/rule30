import Rule30.BobbinRelayRailFifteenSum

/-!
Compile all 3^4 two-input update tables into the same fixed width.
An entry 0 subtracts one, 1 holds, and 2 adds one. For a fixed table
each initial ray depends on at most one of the two runtime inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Truth := Bool → Bool → Bool
abbrev Table := Bool → Bool → Fin 3
abbrev Wire := (Bool → Bool) × (Bool → Bool)

def connect (w : List Wire) (a b : Bool) : Block :=
  w.map fun p => (p.1 a,p.2 b)

/-- At an address (u,v), a false table entry is detected by a zero
only on that input. Every other input makes this clause high. -/
def clause (f : Truth) (u v : Bool) : Wire :=
  (fun a => (a != u) || f u v, fun b => b != v)

def bank (f : Truth) : List Wire :=
  [clause f false false,clause f false true,clause f true false,clause f true true]

def wiring (t : Table) :=
  bank (fun a b => decide (1≤(t a b).val)) ++ bank (fun a b => decide (2≤(t a b).val))

def compile (t : Table) := connect (wiring t)

theorem raw (z : List Wire) (k : Nat) :
    (∀ a b c,layout (connect z a b) k=layout (connect z a c) k) ∨
    (∀ a b c,layout (connect z b a) k=layout (connect z c a) k) := by
  induction z generalizing k with
  | nil => exact .inl (fun _ _ _ => rfl)
  | cons w z ih =>
    by_cases r : k<185
    · left
      intro a b c
      simp only [connect,List.map_cons,layout,Rec.concat,if_pos (show k<504 by omega)]
      exact ((separate _ _).1 ⟨k,r⟩).trans ((separate _ _).1 ⟨k,r⟩).symm
    by_cases h : k<504
    · right
      intro a b c
      simp only [connect,List.map_cons,layout,Rec.concat,if_pos h]
      have u : k-185<319 := by omega
      rw [show k=185+(k-185) by omega]
      exact ((separate _ _).2 ⟨_,u⟩).trans ((separate _ _).2 ⟨_,u⟩).symm
    simp only [connect,List.map_cons,layout,Rec.concat,if_neg h]
    exact ih (k-504)

theorem disjoint (t : Table) (k : Nat) :
    (∀ a b c,layout (compile t a b) k=layout (compile t a c) k) ∨
    (∀ a b c,layout (compile t b a) k=layout (compile t c a) k) :=
  raw (wiring t) k

theorem width (t : Table) (a b : Bool) : extent (compile t a b)=4032 := rfl

theorem subtotal (f : Truth) (a b : Bool) :
    total (connect (bank f) a b)=15+(f a b).toNat := by
  cases a <;> cases b <;>
    simp [connect,bank,clause,gain,total,Bool.toNat] <;> omega

theorem tally (t : Table) (a b : Bool) :
    total (compile t a b)=30+(t a b).val := by
  unfold compile wiring
  rw [show ∀ u v,connect (u++v) a b=connect u a b ++ connect v a b from
    fun u v => List.map_append,total_join,subtotal,subtotal]
  have e : ∀i : Fin 3,15+(decide (1≤i.val)).toNat+(15+(decide (2≤i.val)).toNat)
      =30+i.val := by decide +kernel
  exact e (t a b)

theorem update {x : Tape} {n i : Nat} {t : Table} {a b : Bool}
    (h : Has x n i) (v : Here x n (compile t a b)) (ok : 0<i+(t a b).val) :
    Has (passes x 465) (n+4032) (i+(t a b).val-1) := by
  have e := sum h v
  rw [width,tally] at e
  have q := e.drop (j:=31) (by omega)
  rwa [show i+(30+(t a b).val)-31=i+(t a b).val-1 by omega] at q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
