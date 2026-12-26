import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnArray

/-! A chronological sequence of physical writes. The next tag
is evaluated on a raw earlier output, or on the same selector
when the order requests a hold. Each visit has its own date. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

attribute [local irreducible] cell

theorem launchCheck (op c : Bool) :
    let v := walk (2*panel op c) 38
    v.testBit 2=false ∧ v.testBit 1=selector op c ∧ v.testBit 0=false := by
  decide +revert +kernel

structure Launch (x : Row) (op c : Bool) : Prop where
  pins : x 6=(!op) ∧ x 0=c
  guard : cell x 38 1=false
  selectorAt : cell x 38 0=selector op c
  target : cell x 38 (-1)=false
  copy : Move x 0 38 39
  output : cell x 39 (-1)=selector op c

variable {x : Row} {op c : Bool} {rs ss : List Order}

theorem launch (h : Installed x op c (tape rs)) : Launch x op c := by
  have e : Suffix x 0 (-1) (2*panel op c) := by
    intro i
    cases i with
    | zero =>
      have y : cell x 0 (-1)=false := h.payload.head 0 (by simp)
      rw [Int.natCast_zero,Int.add_zero,y,Nat.testBit_zero]
      simp
    | succ i =>
      rw [Nat.testBit_succ,show 2*panel op c/2=panel op c by omega,
        show (-1:Int)+↑(i+1:Nat)=0+↑i by omega,h.controller]
  have b := launchCheck op c
  have g : cell x 38 1=false := (e.after 38 2).trans b.1
  have p : cell x 38 0=selector op c := (e.after 38 1).trans b.2.1
  have q : cell x 38 (-1)=false := (e.after 38 0).trans b.2.2
  have z : Move x 0 38 39 := low g
  refine ⟨⟨?_,?_⟩,g,p,q,z,?_⟩
  · rw [←start x 6]
    exact (h.controller 6).trans (pins op false false c).2.2.2.1
  · rw [←start x 0]
    exact (h.controller 0).trans ((show ∀a b : Bool,(panel a b).testBit 0=b by decide +kernel) op c)
  have s := z.handed
  rw [show (0:Int)-1= -1 by decide,p,q,Bool.false_xor] at s
  exact s

/-- There is no test for a predicted answer in the schedule.
An address is either retained or read from one actual site. -/
inductive Execution (x : Row) (m : Nat) : Nat → Bool → List Order → Prop
  | done (i a) : Execution x m i a []
  | step {i : Nat} {r : Order} {rs : List Order} {a : Bool}
      (act : Visit x (stamp m i) (position i) a r)
      (time : stamp m i+1<stamp m (i+1))
      (rest : Execution x m (i+1) (emit x (stamp m i) (position i) r.route a) rs) :
      Execution x m i a (r::rs)

theorem sequence (h : Installed x op c (tape (rs++ss))) (m : Nat) :
    Execution x m rs.length (select op c rs) ss := by
  induction ss generalizing rs with
  | nil => exact .done _ _
  | cons r ss ih =>
    have v := scheduled h m
    refine .step v (later _ _) ?_
    rw [v.output]
    have e := ih (rs:=rs++[r]) (by simpa using h)
    simpa [select,List.foldl_append] using e

theorem run (y : Row) (op c : Bool) (rs : List Order) :
    let x := row y op c rs
    Launch x op c ∧ ∀m : Nat,39<stamp m 0 ∧ Execution x m 0 (cell x 39 (-1)) rs := by
  have h : Installed (row y op c rs) op c (tape rs) := setup y op c _
  have z := launch h
  refine ⟨z,fun m => ⟨?_,?_⟩⟩
  · have k := large (29+66*0) m
    rw [stamp]
    omega
  rw [z.output]
  exact sequence (rs:=[]) (ss:=rs) h m

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
