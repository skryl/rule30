import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadFire

/-!
Initial positions of the two readers require no access to the pulse count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {y : Row} {l : Int} {w n i j B : Nat} {x : Tape} {b c : Bool}

theorem openAt (a : l%2=0) (h : ∀i : Nat,y (l-↑i)=padded w false i)
    (p : ∀r : Fin 51,44≤r.val → padded w false r.val=stripe false r.val)
    (s : padded w false 43=true) : Edge y (l-43) := by
  refine ⟨by omega,?_,?_⟩
  · intro z r
    let u := (l-z).toNat
    have b : 44≤u := by unfold u;omega
    rw [show z=l-↑u by unfold u;omega,h]
    have d : padded w false u=stripe false u := by
      by_cases f : u<51
      · exact p ⟨u,f⟩ b
      rw [padded,if_neg f]
    rw [d,stripe]
    apply decide_eq_decide.mpr
    simp
    omega
  have v : y (l-43)=true := (h 43).trans s
  simp [v]

theorem beginOne (e : n%2=0) (h : drop x n=raw) :
    Edge (RingScan.row x) (-↑n-43) := by
  apply openAt (w:=0x558d0faf203d5) (by omega)
  · intro i
    rw [RingScan.row,if_neg (by omega),show (-(-↑n-↑i):Int).toNat=n+i by omega]
    exact congrFun h i
  · decide +kernel
  decide

theorem beginTwo (h : Reread.Ready x n (B+i) j b (Recovery.stock c)) :
    Edge (Double.config x n) (-951) := by
  have v := (Recovery.exteriors h).2.1
  exact openAt (w:=0x55f68c349eae1) (l:= -908) (by decide) v
    (by decide +kernel) (by decide)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
