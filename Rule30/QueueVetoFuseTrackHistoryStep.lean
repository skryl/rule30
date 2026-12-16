import Rule30.QueueVetoFuseTrackHistoryEdge

/-! Every actual transition is one of the certified transitions.
The last branch permits an arbitrary advance of at least thirteen
sites, including any continuation beyond the certified window. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {a b p : Int}

theorem Edge.allowed (g : Edge x a p)
    (k : Edge (step x) b (p+39+(b-a))) :
    Allow (rate x a p) (rate (step x) b (p+39+(b-a))) (b-a+1).toNat := by
  have t := g.test.2
  unfold Test at t
  have e := k.2
  have l := g.lower k
  have ok (i : Int) (r : i<b) : step x i=bit (p+39+(i-a)) := by
    rw [k.1 _ r];congr 1;omega
  by_cases u : b=a-1
  · rw [u,show p+39+(a-1-a)=p+38 by omega] at e ⊢
    rw [if_pos e] at t
    unfold rate
    rw [Int.sub_add_cancel,show a-1+2=a+1 by omega,
      show a-1+3=a+2 by omega,show (a-1-a+1).toNat=0 by omega]
    exact t
  have z := ok (a-1) (by omega)
  rw [show p+39+(a-1-a)=p+38 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases v : b=a
  · rw [v,show p+39+(a-a)=p+39 by omega] at e ⊢
    rw [if_pos e] at t
    rw [show (a-a+1).toNat=1 by omega]
    exact t _
  have z := ok a (by omega)
  rw [show p+39+(a-a)=p+39 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases w : b=a+1
  · rw [w,show p+39+(a+1-a)=p+40 by omega] at e ⊢
    rw [if_pos e] at t
    unfold rate
    rw [show a+1+1=a+2 by omega,show (a+1-a+1).toNat=2 by omega]
    exact t _ _
  have z := ok (a+1) (by omega)
  rw [show p+39+(a+1-a)=p+40 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  by_cases y : b=a+2
  · rw [y,show p+39+(a+2-a)=p+41 by omega] at e ⊢
    rw [if_pos e] at t
    rw [show (a+2-a+1).toNat=3 by omega]
    exact t _ _ _
  have z := ok (a+2) (by omega)
  rw [show p+39+(a+2-a)=p+41 by omega] at z
  rw [if_neg (not_not_intro z)] at t
  obtain ⟨r,f⟩ := t
  by_cases h : b-a<13
  · let i : Fin 10 := ⟨(b-a-3).toNat,by omega⟩
    have j := f i
    rw [show p+42+↑i.val=p+39+(b-a) by unfold i;dsimp;omega,
        show 4+i.val=(b-a+1).toNat by unfold i;dsimp;omega] at j
    exact j _ _ _
  rw [Allow,if_neg (by omega)]
  exact .inl (by omega)

end Rule30.QueueVeto.FuseTrack.History
