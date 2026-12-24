import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankAction

/-!
A fixed 216-cell physical receiver with the same two periodic exteriors at every input size.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def plateBits : Nat := 0x8f30a5c72ace6e2e2da045e15555555555555555555f68c349eae1
def plate (i : Nat) := if i<216 then plateBits.testBit i else stripe false i

theorem farPlate : tail plate 216 false := by
  intro i l
  rw [plate,if_neg (by omega)]

theorem load : fillTrace Double.phase plate=seed := by
  let x : Nat := 0x555555555555558f30a5c72ace6e2e2da045e15555555555555555555f68c349eae1
  let y : Nat := 0x555555555555555555555555555555555558f155555555555555555556ecbf5171df
  have a : ∀i : Fin 272,plate i.val=x.testBit i.val := by decide +kernel
  have b : ∀i : Fin 272,seed i.val=y.testBit i.val := by decide +kernel
  have e : Repeat.manyBits Double.phase x%2^272=y%2^272 := by decide +kernel
  funext i
  by_cases l : i<272
  · rw [fillLocalMany (y:=x.testBit) (n:=272) (fun j h => a ⟨j,h⟩) _ _ l,
      Repeat.many_ok,b ⟨i,l⟩]
    have v := congrArg (fun w : Nat => w.testBit i) e
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using v
  have f := far farPlate Double.phase
  change tail _ 272 false at f
  rw [f i (by omega),paddedSeed i (by omega)]

variable {x : Tape} {n N B i j : Nat} {b c : Bool}

theorem placed (r : Reread.Ready x n (B+i) j b (stock c)) :
    drop x (n+1315)=plate := by
  obtain ⟨h,d⟩ := r.across
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (charged j)
  have v : At (steps x 28) (n+1315) (train pulse (residual (j != 0) c) (rearCount j)) :=
    h.backward
  rw [e,Nat.add_comm 2 m] at v
  have u : At (steps x 28) (n+1315) Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++train pulse (residual (j != 0) c) m) v).1
  have z := peel u (load.trans d.symm)
  change drop (passes (steps x 28) 28) _=plate at z
  rwa [reverse_cancel] at z

theorem patch (u : i≤N) (v : j≤N) (c : Bool) :
    (∀q : Nat,initial N i j c (-908-↑q)=plate q) ∧
    (∀z : Int,z≤ -1124 → initial N i j c z=decide (z%2=0)) ∧
    ∀z : Int,↑(depth N i j+407 : Nat)<z → initial N i j c z=false := by
  have e (q : Nat) : initial N i j c (-908-↑q)=plate q := by
    have h := congrFun (layerEq (tape N i j c) (depth N i j) 0) q
    rw [steps,placed (ready u v c)] at h
    exact h
  refine ⟨e,?_,fun z l => RingScan.blank _ _ (by omega)⟩
  intro z l
  let q := (-908-z).toNat
  rw [show z= -908-↑q by unfold q;omega,e,farPlate _ (by unfold q;omega),stripe]
  apply decide_eq_decide.mpr
  simp
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
