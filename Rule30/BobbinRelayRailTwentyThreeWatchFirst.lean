import Rule30.BobbinRelayRailTwentyThreeWatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
A first departure at any ordinary tick of any installation leaves
the decoder correct. Only the two eastern cells in the window may
differ at that tick. The alarm itself has no time or seed argument.
-/

variable {x y : Row} {p : Int} {t T l : Nat} {b : Bool}

theorem core (e : seen (frame x t) p=seen (frame y t) p) (j : Fin 9) (l : 2≤j.val) :
    seen (frame x (t+1)) p j=seen (frame y (t+1)) p j := by
  have a := congrFun e j
  have c := congrFun e ⟨j.val-1,by omega⟩
  have d := congrFun e ⟨j.val-2,by omega⟩
  simp only [seen,frame] at a c d ⊢
  rw [run,run,Rule30.step,Rule30.step,
    show p-171-↑j.val+↑(t+1:Nat)-1=p-171-↑j.val+↑t by omega,
    show p-171-↑j.val+↑(t+1:Nat)+1=p-171-↑(j.val-2:Nat)+↑t by omega,
    show p-171-↑j.val+↑(t+1:Nat)=p-171-↑(j.val-1:Nat)+↑t by omega,
    a,c,d]

theorem local_decode {v w : View} (z : ∀ j : Fin 9, 2≤j.val → v j=w j) :
    decode v=decode w := by
  have f : key v=key w := by
    rw [key,key,z 2 (by decide),z 3 (by decide),z 4 (by decide),z 5 (by decide),
      z 6 (by decide),z 7 (by decide),z 8 (by decide)]
  exact congrArg (fun v' : Nat => let k := (table >>> (6*v'))%64
                                  (decide (23≤k),⟨k%23,by omega⟩) : Nat → State) f

theorem predicted (e : seen (frame x t) p=code (state b t)) :
    decode (seen (frame x (t+1)) p)=state b (t+1) := by
  have nom (u : Nat) :
      seen (frame (board p (fun _ => b)) u) p=code (state b u) := by
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] using
      at_tick (load p (fun _ => b)) 0 u
  have z := local_decode (core (e.trans (nom t).symm))
  rw [nom,decodes] at z
  exact z

theorem depart (h : ∀ t≤l, seen (frame x t) p=code (state b t))
    (d : seen (frame x T) p≠code (state b T)) :
    ∃ t, l<t ∧ t≤T ∧ alarm (seen (frame x t) p)=true ∧
      decode (seen (frame x t) p)=state b t ∧
        ∀u<t, seen (frame x u) p=code (state b u) := by
  let a := fun u => decide (seen (frame x u) p≠code (state b u))
  let w := Odometer.first a T
  obtain ⟨bound,prior,last⟩ := Odometer.first_spec a T
  have g : seen (frame x w) p≠code (state b w) := by
    intro q
    have eq : w=T := last (by change a w=false; simp [a,q])
    rw [eq] at q
    exact d q
  have q (u : Nat) (hu : u<w) : seen (frame x u) p=code (state b u) := by
    simpa [a,Odometer.blank] using prior u hu
  have pos : l<w := Nat.lt_of_not_le (fun r => g (h w r))
  have f : decode (seen (frame x w) p)=state b w := by
    have r := predicted (q (w-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1≤w)] at r
    exact r
  exact ⟨w,pos,bound,by rw [alarm,f,decide_eq_true g],f,q⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
