import Rule30.PentaPostRhythm

/-! Bounded eastern decoration admits only finitely many distinct
quiet rows, even when the possible western half-lines are arbitrary. -/
namespace Rule30.Penta.Post.Rhythm
set_option Elab.async false
open Plan.Packed (pack pack_bit pack_lt)

def key (x : Row) (i : Int) (T K L : Nat) :=
  pack (fun n => x (i+↑L-↑n)) (T+2*K+L)

variable {x y : Row} {i : Int} {T K L : Nat}

theorem key_small (x : Row) (i : Int) (T K L : Nat) :
    key x i T K L < 2^(T+2*K+L) := pack_lt _ _

theorem decode (a : Quiet x i T K) (b : Quiet y i T K)
    (east : ∀z>i+↑L,x z=y z) (e : key x i T K L=key y i T K L) : x=y := by
  apply rigid a b
  intro z l
  by_cases g : i+↑L<z
  · exact east z g
  let n := (i+↑L-z).toNat
  have u : n<T+2*K+L := by unfold n;omega
  have h := congrArg (fun k : Nat => k.testBit n) e
  simp only [key,pack_bit,decide_eq_true u,Bool.true_and,
    show i+↑L-↑n=z by unfold n;omega] at h
  exact h

theorem budget (rows : Nat → Row) (i : Int) (T K L : Nat)
    (east : ∀a b,∀z>i+↑L,rows a z=rows b z)
    (distinct : ∀a b,a<b → b≤2^(T+2*K+L) → rows a≠rows b) :
    ∃n,n≤2^(T+2*K+L) ∧ ¬Quiet (rows n) i T K := by
  obtain ⟨a,b,h,l,e⟩ := Cascade.duplicate _ (fun n => key (rows n) i T K L)
    (fun _ => key_small _ _ _ _ _)
  by_cases z : Quiet (rows a) i T K
  · exact ⟨b,l,fun w => distinct a b h l (decode z w (east a b) e)⟩
  exact ⟨a,by omega,z⟩

end Rule30.Penta.Post.Rhythm
