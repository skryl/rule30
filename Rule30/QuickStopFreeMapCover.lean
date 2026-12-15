import Rule30.QuickStopFreeMap

/-! An upper bound on a possible finite observation. Each state
has its own width. The proof may discard cells on the right,
and always allows both choices for the next unknown cell. -/
namespace Rule30.Quick.Stop.Free.Port.Map

structure Cover where
  size : Nat
  data : Nat
  routes : Nat

def Cover.width (a : Cover) (i : Nat) := (a.data >>> (45*i+39))%64
def Cover.get (a : Cover) (i : Nat) := (a.data >>> (45*i))%549755813888
def Cover.next (a : Cover) (i : Nat) (b : Bool) := (a.routes >>> (18*i+9*b.toNat))%512
def Cover.has (a : Cover) (x : Row) :=
  ∃ i : Fin a.size,Upper x (a.width i.val) (a.get i.val)

abbrev Leads (a b : Cover) (t : Nat) :=
  ∀ i : Fin a.size,a.get i.val<2^a.width i.val ∧
    ∀ u : Bool,
      let j := a.next i.val u
      j<b.size ∧ b.width j≤a.width i.val ∧
      Watched.tick ((0x7c3:Nat).testBit (t%11))
        (entry (a.width i.val) (a.get i.val) u)%2^b.width j=b.get j

abbrev Enter (a : Cover) (i p z : Nat) :=
  ∀ k : Fin (2^p),
    let j := (z >>> (7*k.val))%128
    j<a.size ∧ a.width j≤30+p ∧ (key i+2^30*k.val)%2^a.width j=a.get j

variable {x : Row} {t i p z : Nat} {a b : Cover}

theorem enter (h : Profile x i) (l : i<1024) (e : Enter a i p z) : a.has x := by
  obtain ⟨v,u,f⟩ := Upper.witness x (30+p)
  have k : v%2^30=key i%2^30 := residue (fun j g => u j (by omega)) h.2
  rw [Nat.mod_eq_of_lt (short l)] at k
  have g : v/2^30<2^p := by
    rw [Nat.div_lt_iff_lt_mul (by decide),Nat.mul_comm,←Nat.pow_add]
    exact f
  obtain ⟨q,y,r⟩ := e ⟨_,g⟩
  have w := Nat.mod_add_div v (2^30)
  rw [k] at w
  dsimp only at r
  rw [w] at r
  exact ⟨⟨_,q⟩,trim u y r⟩

theorem step (u : a.has x) (e : x 0=(0x7c3:Nat).testBit (t%11))
    (g : Leads a b t) : b.has (Rule30.step x) := by
  obtain ⟨j,h⟩ := u
  obtain ⟨v,q⟩ := extend h (g j).1
  obtain ⟨l,m,y⟩ := (g j).2 v
  have r := q.step
  rw [e] at r
  exact ⟨⟨_,l⟩,trim r m y⟩

theorem follow {layer : Nat → Cover} {n : Nat} (g : ∀ t : Fin n,Leads (layer t.val) (layer (t.val+1)) t.val)
    (u : (layer 0).has x) (m : t≤n)
    (e : ∀ j<t,run x j 0=(0x7c3:Nat).testBit (j%11)) :
    (layer t).has (run x t) := by
  induction t with
  | zero => exact u
  | succ t ih => exact step (ih (by omega) (fun j h => e j (by omega))) (e _ (by omega)) (g ⟨t,m⟩)

end Rule30.Quick.Stop.Free.Port.Map
