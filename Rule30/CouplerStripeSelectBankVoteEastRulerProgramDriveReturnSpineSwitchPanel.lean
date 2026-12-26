import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchExecute

/-! Seven single-cell inputs, blank exteriors and one physical
chain from the first rank through all higher ranks. The
computed address selects the fifth rank's actual location. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def panel (p q a b e g z : Bool) :=
  place (fun _ => false) p q a b e ⟨g,z⟩

theorem isolated (p q a b e : Bool) (k : Fin 34) :
    k.val≠18 → k.val≠17 → k.val≠4 → k.val≠1 → k.val≠0 →
    (code p q a b e).testBit k.val=(code false false false false false).testBit k.val := by
  cases p <;> cases q <;> decide +revert +kernel

theorem literalSite (p q a b e g z : Bool) :
    let x := panel p q a b e g z
    x (-15)=p ∧ x (-16)=q ∧ x (-29)=a ∧ x (-32)=b ∧ x (-33)=e ∧
    x (-34)=g ∧ x (-35)=z := by
  have h : Suffix (panel p q a b e g z) 0 (-35) (bits p q a b e ⟨g,z⟩) := Drive.load _ _ _
  have y := pins (show Holds _ p q a b e from trim h)
  have f := apart p q a b e ⟨g,z⟩
  exact ⟨y.first,y.second,y.high,y.low,y.out,(start _ _).symm.trans
    ((h 1).trans f.2.1),(start _ _).symm.trans ((h 0).trans f.1)⟩

theorem limits (p q a b e g z : Bool) :
    let x := panel p q a b e g z
    (∀i : Int,i< -35 → x i=false) ∧ Spine.emptyEast x 0 := by
  have h : Suffix (panel p q a b e g z) 0 (-35) (bits p q a b e ⟨g,z⟩) := Drive.load _ _ _
  exact ⟨fun i l => if_pos l,(pins (show Holds _ p q a b e from trim h)).east⟩

theorem fixed (p q a b e g z : Bool) (i : Int)
    (h : i≠ -15) (f : i≠ -16) (u : i≠ -29) (v : i≠ -32)
    (w : i≠ -33) (l : i≠ -34) (n : i≠ -35) :
    panel p q a b e g z i=panel false false false false false false false i := by
  by_cases y : i< -35
  · exact ((limits ..).1 i y).trans (((limits ..).1 i y).symm)
  by_cases k : 0<i
  · rw [(limits ..).2 i (by omega),(limits ..).2 i (by omega)]
  have bit (p q a b e g z : Bool) :
      panel p q a b e g z i=(code p q a b e).testBit (i+33).toNat := by
    have o : Suffix (panel p q a b e g z) 0 (-35) (bits p q a b e ⟨g,z⟩) :=
      Drive.load _ _ _
    have c := trim o (i+33).toNat
    rw [start,show (-33:Int)+↑(i+33).toNat=i by omega] at c
    exact c
  rw [bit,bit]
  exact isolated p q a b e ⟨(i+33).toNat,by omega⟩
    (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)

private theorem minimum (x : Row) (a : x 0=true) (n : Nat)
    (h : ∀i : Int,i< -↑n → x i=false) : ∃m,Flow.Edge x m := by
  induction n with
  | zero => exact ⟨0,a,h⟩
  | succ n ih =>
    cases z : x (-↑(n+1:Nat)) with
    | true => exact ⟨_,z,h⟩
    | false =>
      apply ih
      intro i l
      by_cases e : i= -↑(n+1:Nat)
      · rwa [e]
      exact h i (by omega)

theorem row (p q a b e g z : Bool) :
    let x := panel p q a b e g z
    ∃m,Spine.Valid ⟨x,m⟩ 0 64 ∧ Holds x p q a b e ∧
      registers x 0=⟨g,z⟩ ∧ ∀n,Block x n p q a b e := by
  let x := panel p q a b e g z
  have v : Suffix x 0 (-35) (bits p q a b e ⟨g,z⟩) := Drive.load _ _ _
  have h : Holds x p q a b e := trim v
  obtain ⟨m,d⟩ := minimum x (pins h).top 35 (limits p q a b e g z).1
  exact ⟨m,⟨(pins h).east,d,h.beacon,h.clock⟩,h,ongoing _ _ _ _ _ _ _⟩

theorem levels (p q a b e g z : Bool) :
    let x := panel p q a b e g z
    ∃r,Spine.Field x 64 r ∧
      ∀m,Bridge.marker (r 0)= -15 ∧ Bridge.marker (r 1)= -16 ∧
        Bridge.marker (r 5)=chosen x (8192*m) ∧ Block x m p q a b e := by
  obtain ⟨m,v,h,_,s⟩ := row p q a b e g z
  refine ⟨_,v.field,fun n => ?_⟩
  obtain ⟨t,u,w⟩ := rank h v.field n
  exact ⟨t,u,w,s n⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
