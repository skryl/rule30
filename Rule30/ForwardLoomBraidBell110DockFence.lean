import Rule30.ForwardLoomBraidBell110DockCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

/-! For a strip with a known pair of eastern edge cells on
each tick, the final strip determines every previous strip. -/
open Plan.Packed (join_left join_right bit update_bit)
variable {x : Row} {j : Int} {i n w z q u e a : Nat}

theorem reverseStep (right : Strip x (j+w) 2 q)
    (last : Has (Ruler.frame x 1) j w (tick w q z)) : Has x j w z := by
  let v := join 1 w z q
  have a : ∀d : Nat,∀k : Nat,w≤d+k → k<w+2 → v.testBit k=x (j+k) := by
    intro d
    induction d with
    | zero =>
      intro k l r
      have t := join_right (L:=1) (x:=z) (y:=q) (j:=0) (i:=k) (n:=w) (by omega)
      simp only [bit,Nat.one_mul,Nat.add_zero] at t
      rw [←right _ (show k-w<2 by omega),show j+w+↑(k-w:Nat)=j+↑k by omega] at t
      exact t
    | succ d ih =>
      intro k l r
      by_cases b : w≤d+k
      · exact ih k b r
      have m := last k (by omega)
      rw [Ruler.frame] at m
      have a := Rotor.tick x (j+k)
      rw [Ruler.frame] at a
      rw [a] at m
      have c := update_bit (L:=1) (i:=k) (j:=0) v
      simp only [bit,Nat.one_mul,Nat.add_zero,ih (k+1) (by omega) (by omega),
        ih (k+2) (by omega) (by omega),show j+↑(k+1:Nat)=j+↑k+1 by omega,
        show j+↑(k+2:Nat)=j+↑k+2 by omega] at c
      have eq : localRule (v.testBit k) (x (j+k+1)) (x (j+k+2))=
          localRule (x (j+k)) (x (j+k+1)) (x (j+k+2)) := c.symm.trans m
      exact (by decide : ∀a b c d : Bool,localRule a c d=localRule b c d → a=b) _ _ _ _ eq
  intro k l
  have h := join_left (L:=1) (j:=0) (x:=z) (y:=q) (by decide) l
  simp only [bit,Nat.one_mul,Nat.add_zero] at h
  exact h.symm.trans (a w k (by omega) (by omega))

theorem fenced {f : Nat → Nat}
    (g : fence f w e a i z u n=true) (l : n≤i) (b : i<w)
    (edge : ∀r,r<n → Strip (Ruler.frame x r) (j+w) 2 (f (a+r)))
    (last : Has (Ruler.frame x n) j w e) :
    Has x j w z ∧ ∀r : Nat,r<n → u.testBit r=run x r (j+i) := by
  induction n generalizing a i z u x with
  | zero =>
    rw [fence] at g
    rw [Ruler.origin] at last
    refine ⟨?_,fun _ h => by omega⟩
    exact last.replace (by omega) (by rw [agree] at g ⊢;exact beq_iff_eq.mpr (beq_iff_eq.mp g).symm)
  | succ n ih =>
    rw [fence,Bool.and_eq_true,beq_iff_eq] at g
    have e0 := edge 0 (by omega)
    rw [Ruler.origin,Nat.add_zero] at e0
    have m : Has (Ruler.frame (Ruler.frame x 1) n) j w e := by
      rw [←Ruler.add,Nat.add_comm]
      exact last
    have next := ih g.2 (by omega) (by omega) (x:=Ruler.frame x 1) (by
      intro r h
      rw [←Ruler.add,show a+1+r=a+(1+r) by omega]
      exact edge _ (by omega)) m
    have start := reverseStep (z:=z) e0 next.1
    refine ⟨start,?_⟩
    intro r h
    cases r with
    | zero => exact g.1.symm.trans (start _ b)
    | succ r =>
      have p := next.2 r (by omega)
      rw [Nat.testBit_shiftRight,Nat.add_comm] at p
      have eq : run (Ruler.frame x 1) r (j+↑(i-1:Nat))=run x (r+1) (j+i) := by
        have c := congrFun (Ruler.add x 1 r) (j+↑(i-1:Nat)-r)
        rw [Ruler.frame,Ruler.frame,show j+↑(i-1:Nat)-↑r+↑(1+r:Nat)=j+↑i by omega,
          Int.sub_add_cancel,Nat.add_comm 1] at c
        exact c.symm
      exact p.trans eq

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
