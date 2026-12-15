import Rule30.CompassBellApertureSevenTwistPacket

namespace Rule30.Watched.Control.Seven.Edge.Twist
open FeedRail
open Torch (pull mix)

def rest (m : Nat) := 336*(m+1)
def blocks (m : Nat) := rest m+5*m
def front (m : Nat) := shift (15*(blocks m+1)) Torch.head
def stream (cs : List Command) :=
  mix 0 (front cs.length)
    (pull 56 (endSite (blocks cs.length)) (packet (rest cs.length) cs))
def complete (cs : List Command) := 56+cost cs

theorem ready (m : Nat) : Rotor.Loaded (front m) (blocks m+1) := by
  refine ⟨0x77c657c1,by unfold Onward;decide +kernel,?_⟩
  intro i l
  rw [front,shiftTrain,shift,shift,row]
  by_cases h : i-↑(15*(blocks m+1):Nat)≤0
  · rw [Torch.head,if_neg (by omega),Seven.left _ _ h]
  obtain ⟨j,a⟩ : ∃ j : Nat,i-↑(15*(blocks m+1):Nat)=1+↑j :=
    ⟨(i-↑(15*(blocks m+1):Nat)-1).toNat,by omega⟩
  rw [a,Seven.right,Torch.head,if_pos (by omega),show ((1:Int)+↑j-1).toNat=j by omega]

theorem sweep (m : Nat) : Lane (front m) 56 (endSite (blocks m)) := by
  obtain ⟨x,u,v⟩ := (ready m).replace (15*blocks m+56)
  have g := (phaseGap false u).1
  have l : Stable (row (extend x)) := fun _ a => left _ _ a
  intro d e i w
  rw [cone v d i (by unfold endSite at *;omega),←train_step,shiftTrain,moved,shift,
    Duet.Loop.naturalLeft l (d:=d) (fun j p => g.silent j
      (by change j<56;omega)) _ (by unfold endSite at *;omega),
    wall,wall,show (i-↑(15*blocks m:Nat))%15=i%15 by omega]

theorem loaded (m : Nat) : Front (run (front m) 56) (blocks m) false := by
  intro n
  obtain ⟨x,u,v⟩ := (ready m).replace (n+56)
  have g := transport (blocks m) (phaseGap false u).1
  rw [train_step] at g
  refine ⟨x,u,?_⟩
  intro i a
  rw [cone v 56 i (by omega)]
  exact congrFun g.eq i

theorem geometry (cs : List Command) :
    1≤lower (rest cs.length) cs-18*56 ∧ 1≤endSite (blocks cs.length) := by
  unfold lower rest cost endSite blocks
  unfold rest
  omega

theorem startup (cs : List Command) :
    Stable (stream cs) ∧ Trace (rest cs.length) cs false (run (stream cs) 56) ∧
    (∀ i<complete cs,¬alarm.fires (run (stream cs) i)) ∧
    Front (run (stream cs) (complete cs)) (rest cs.length) (final cs false) := by
  let m := cs.length
  have v := regular (d:=56) (finite (rest cs.length) cs) (by decide)
  have e : remaining (rest cs.length) cs=blocks m := rfl
  rw [e] at v
  obtain ⟨u,w⟩ := geometry cs
  have a := sweep m
  have p : run (stream cs) 56=combined (rest cs.length) cs (run (front m) 56) :=
    arrival a v (by decide)
  have t : Front (run (front m) 56) (remaining (rest cs.length) cs) false := loaded m
  obtain ⟨k,l,f⟩ := transmit t (by omega)
  rw [complete,run_add,p]
  refine ⟨?_,k,?_,f⟩
  · intro i z
    have h := (v.back.2 0 (by decide)).lower i (by omega)
    rw [run] at h
    rw [stream,Torch.base h,(ready _).ready _ z]
  intro i y
  by_cases j : i<56
  · exact avoid a v (by omega) w i j
  rw [show i=56+(i-56) by omega,run_add,p]
  exact l _ (by omega)

end Rule30.Watched.Control.Seven.Edge.Twist
