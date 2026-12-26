import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnLink

/-! At a selected site the addressed data bit and the two
independent inputs occupy adjacent sites. In one tick it both
drives a CNOT and gates the CNOT immediately to its west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] cell

def emit (x : Row) (t : Nat) (j : Int) (p : Route) (a : Bool) :=
  choose p a (cell x t j) (cell x (t+1) (j-1)) (cell x (t+1) (j-2))

structure Visit (x : Row) (t : Nat) (j : Int) (a : Bool) (r : Order) : Prop where
  input : cell x 0 j=r.entry.d ∧ cell x 0 (j-1)=r.entry.z ∧ cell x 0 (j-2)=r.entry.u
  guard : cell x t (j+1)=false
  data : cell x t j=updateBit r.entry a
  first : cell x t (j-1)=r.entry.z
  second : cell x t (j-2)=r.entry.u
  copied : Move x j t (t+1)
  sum : cell x (t+1) (j-1)=(r.entry.z ^^ updateBit r.entry a)
  branch : cell x (t+1) (j-2)=(r.entry.u ^^ (r.entry.z || updateBit r.entry a))
  output : emit x t j r.route a=forward a r

variable {x : Row} {t : Nat} {o j : Int} {a : Bool} {r : Order}

theorem Visit.opened (h : Visit x t j a r) (b : updateBit r.entry a=false) :
    Move x (j-1) t (t+1) := by
  apply low
  rw [Int.sub_add_cancel,h.data,b]

theorem Visit.blocked (h : Visit x t j a r) (b : updateBit r.entry a=true) :
    cell x (t+1) (j-2)=(!r.entry.u) := by
  rw [h.branch,b,Bool.or_true,Bool.xor_true]

theorem seen (h : Fits x 0 o (tile r.entry)) (v : Fits x t o ((tile r.entry).take 19))
    (p : history x o t 6=port a) (l : 6≤t) :
    Visit x (t-6) (o-17) a r := by
  obtain ⟨m,n,q⟩ := literal r.entry
  obtain ⟨g,d,z,u⟩ := localRead r.entry a
  have portAt (i : Nat) (k : i<19) :
      cell x (t-6) (o-1-↑i)=sample (scan (port a) ((tile r.entry).take (i+1))) 5 := by
    rw [tap v l i 5 (by simpa) (by decide),p,List.take_take,Nat.min_eq_left (by omega)]
  have A : cell x (t-6) (o-17+1)=false := by
    rw [show o-17+1=o-1-↑(15:Nat) by omega,portAt _ (by decide)]
    exact g
  have B : cell x (t-6) (o-17)=updateBit r.entry a := by
    rw [show o-17=o-1-↑(16:Nat) by omega,portAt _ (by decide)]
    exact d
  have C : cell x (t-6) (o-17-1)=r.entry.z := by
    rw [show o-17-1=o-1-↑(17:Nat) by omega,portAt _ (by decide)]
    exact z
  have D : cell x (t-6) (o-17-2)=r.entry.u := by
    rw [show o-17-2=o-1-↑(18:Nat) by omega,portAt _ (by decide)]
    exact u
  have E := (low A).handed
  rw [C,B] at E
  have F : cell x (t-6+1) (o-17-2)=(r.entry.u ^^ (r.entry.z || updateBit r.entry a)) := by
    rw [update,show o-17-2+1=o-17-1 by omega,Int.sub_add_cancel,D,C,B]
  refine ⟨?_,A,B,C,D,low A,E,F,?_⟩
  · rw [show o-17-2=o-1-↑(18:Nat) by omega,show o-17-1=o-1-↑(17:Nat) by omega,
      show o-17=o-1-↑(16:Nat) by omega]
    exact ⟨(h _ _).trans m,(h _ _).trans n,(h _ _).trans q⟩
  rw [emit,B,E,F]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
