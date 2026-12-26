import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpine

/-! The same addressed packet can drive a chain after any
finite edit west of the launch sites. The new marker
locations again support every counter and gate law. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x y : Row} {j s t k : Nat} {i m : Int} {q r : Nat → Bridge.Point} {b g : Bool}

theorem Field.hit (a : Field x s q) (l : 79≤i) (k : Nat) :
    Flow.site i (index i (q k))=Bridge.marker (q k) ∧ 94+k≤index i (q k) := by
  have z := a.deep k
  unfold Flow.site index
  omega

theorem Field.reaches (a : Field x s q) (l : 79≤i) (v : Send x j i t b g)
    (k : Nat) : Reaches x j i t (q k) k := by
  obtain ⟨w,d⟩ := a.hit l k
  have u (n : Nat) : t+n≤Flow.date x j i t n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have f := Flow.increasing x j i t n
      omega
  refine ⟨w,d,?_,?_,v.chain.handoff _⟩
  · have := u (index i (q k))
    omega
  have p := v.chain.issued (index i (q k))
  rw [w] at p
  exact p

theorem Field.flips (a : Field x s q) (h : Flow.Beacon x j)
    (l : 79≤i) (w : i+1<↑j) (m k : Nat) : Change x j i s q m k := by
  have p := (a.hit l k).1
  obtain ⟨e,f⟩ := a.mark k
  rw [←p,←a.time] at e f
  have d : epoch s (m+2^k)=(q k).tick+epoch s m := by
    have g := a.clock.1
    have v := a.clock.2.1
    have u : s≤s*(m+1) := Nat.le_mul_of_pos_right s (Nat.succ_pos m)
    rw [a.time,pulse,epoch,epoch,show m+2^k+1=2^k+(m+1) by omega,Nat.mul_add]
    omega
  constructor
  · intro n v
    rw [d,Ruler.output,Flow.equalOutput (i:=i) e _ _ _ (by unfold Flow.site;omega)]
  · intro n v
    rw [d,Ruler.date,Flow.equalDate (i:=i) e _ _ _ (by unfold Flow.site;omega)]
  · rw [digit,d,Ruler.output]
    exact Flow.flipOutput e f _ _
  rw [gate,gate,d,Ruler.pause]
  have u := Flow.opposite h w e f (epoch s m)
  exact (show ∀r v : Nat,(r=0 ↔ v≠0) → decide (r=0)=(!decide (v=0)) by
    intro r v a;by_cases e : v=0 <;> simp [e] at a ⊢ <;> simp [a]) _ _ u

theorem Field.lane (a : Field x s q) (h : Flow.Beacon x j)
    (l : 79≤i) (w : i+1<↑j)
    (v : ∀m,Send x j i (epoch s m) b g) : Lane x j i s q b g := by
  have f := a.flips h l w
  exact ⟨v,fun m => a.reaches l (v m),f,counter (fun m k => (f m k).value),
    counter (fun m k => (f m k).next)⟩

theorem Field.retain (a : Field y s r) (h : Flow.Beacon x j)
    (l : 79≤i) (w : i+1<↑j) (v : Lane x j i s q b g)
    (p : Shared i y x) (e : Flow.Edge y m) : Lane y j i s r b g := by
  have z := Flow.inherits h p (by omega)
  exact a.lane z l w (fun n => inheritSend (v.starts n) z w e p)

theorem Field.follow (a : Field x s q) (h : Flow.Beacon x j)
    (l : 79≤i) (w : i+1<↑j) (v : Lane x j i s q b g)
    (u : Shared (Bridge.marker (q k)+1) y x) (z : emptyEast y j) (e : Flow.Edge y m) :
    let q' := levels y j m s
    Field y s q' ∧ Lane y j i s q' b g ∧
    ∀d,d≤k → Bridge.marker (q' d)=Bridge.marker (q d) := by
  have f := a.deep k
  obtain ⟨c,p⟩ := a.continue u z e
  exact ⟨c,c.retain h l w v (fun o r => u o (by omega)) e,p⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
