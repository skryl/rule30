import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnRanks

/-! Literal programming at an arbitrary rank of the reference
hierarchy. The one-cell edit at the chosen marker preserves
every earlier value for all epochs and all launch lanes. Its
own data bit and the following transfer decision are reversed.
No claim about the original deeper ranks is made. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared)
attribute [local irreducible] cell Switch.Register.right

def edit (x : Row) (q : Nat → Bridge.Point) (k : Nat) :=
  Flow.change x (Bridge.marker (q k))

structure Patch (x y : Row) (j : Nat) (i : Int) (s : Nat) (q : Nat → Bridge.Point)
    (k m : Nat) (b g : Bool) : Prop where
  begins : Send y j i (epoch s m) b g
  dates : ∀n,n≤index i (q k)+1 →
    Flow.date y j i (epoch s m) n=Flow.date x j i (epoch s m) n
  earlier : ∀n,n<index i (q k) →
    Flow.output y j i (epoch s m) n=Flow.output x j i (epoch s m) n
  lower : ∀l,l<k → digit y j i s q m l=digit x j i s q m l ∧
    gate y j i s q m l=gate x j i s q m l
  value : digit y j i s q m k=(!digit x j i s q m k)
  decision : gate y j i s q m k=(!gate x j i s q m k)
  transfer : Flow.output y j i (epoch s m) (index i (q k)+1)=
    (Flow.operand y j i (epoch s m) (index i (q k)) ^^ digit y j i s q m k)

variable {x y : Row} {i : Int} {j s : Nat} {b g : Bool}
  {q : Nat → Bridge.Point} {k : Nat}

theorem inheritSend (v : Send x j i s b g) (h : Flow.Beacon y j)
    (w : i+1<↑j) {o : Int} (e : Flow.Edge y o) (a : Shared i y x) :
    Send y j i s b g := by
  have z := proceeds h w e s
  have u := (a.after s i (Int.le_refl _)).trans v.data
  have f := (a.after s (i+1) (by omega)).trans v.guard
  have p : Flow.output y j i s 0=b := by
    rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero,u]
  refine ⟨u,f,p,?_,?_,z⟩
  · rw [Flow.immediate (z.issued 0).toFirst,Flow.date,Flow.site,
      Int.natCast_zero,Int.sub_zero,f]
  rw [z.handoff 0,p,Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]

theorem patch (h : Seed x j) (l : 79≤i) (w : i+1<↑j) (a : Ranks x s q)
    (v : Lane x j i s q b g) (k m : Nat) : Patch x (edit x q k) j i s q k m b g := by
  have z := a.deep h k
  have p := (v.reads m k).site
  let y := edit x q k
  have f : Shared (Bridge.marker (q k)+1) y x := Flow.eastern _ _
  have e : Flow.Edge y (Bridge.marker (q k)) := by
    constructor
    · rw [show y=Flow.change x (Bridge.marker (q k)) by rfl,Flow.oppositeAt,
        East.blank h _ (by omega)]
      rfl
    intro r u
    rw [show y=Flow.change x (Bridge.marker (q k)) by rfl,Flow.change,
      if_neg (by omega),East.blank h _ (by omega)]
  have u := inheritSend (v.starts m) (Flow.inherits (beacon h) f (by omega))
    w e (fun r q => f r (by omega))
  have r := Flow.alternate (beacon h) w (epoch s m) (index i (q k))
  rw [p] at r
  refine ⟨u,r.1,r.2.1,?_,r.2.2.1,?_,u.chain.handoff _⟩
  · intro d c
    have t := a.far h c
    have hd := (v.reads m d).site
    rw [digit,digit,gate,gate,Flow.equalOutput (i:=i) f _ _ _ (by omega),
      Flow.equalPause (i:=i) f _ _ _ (by rw [Flow.nextSite];omega)]
    exact ⟨rfl,rfl⟩
  exact (show ∀r v : Nat,(r=0 ↔ v≠0) → decide (r=0)=(!decide (v=0)) by
    intro r v a;by_cases e : v=0 <;> simp [e] at a ⊢ <;> simp [a]) _ _ r.2.2.2

theorem toggles (h : Seed x j) (l : 79≤i) (w : i+1<↑j) (a : Ranks x s q)
    (v : Lane x j i s q b g) (k m : Nat) :
    let y := edit x q k
    digit y j i s q (m+2^k) k=(!digit y j i s q m k) ∧
    gate y j i s q (m+2^k) k=(!gate y j i s q m k) := by
  have p := patch h l w a v k m
  have r := patch h l w a v k (m+2^k)
  dsimp only
  rw [r.value,r.decision,p.value,p.decision,(v.flips m k).value,(v.flips m k).next]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
