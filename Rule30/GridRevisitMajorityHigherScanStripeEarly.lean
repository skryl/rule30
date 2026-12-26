import Rule30.GridRevisitMajorityHigherScanStripeDelay

/-! A pair already forced two ticks before contact covers the first
few possible interruption dates, before the long rhythm begins. -/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 5300000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] Rule30.run

namespace Higher.Lever.Sweep.Patch
open Field.Crystal

variable {k m l : Nat} {w : List Nat} {a : Tape}

theorem precursor {x : Tape} {n i : Nat} (q : Ready x n i false) :
    steps x (48*i+102) (n+11)=false ∧ steps x (48*i+102) (n+10)=false := by
  have v : Window x n 13 word.testBit := by
    intro j hj
    change drop x n j=_
    rw [q.memory,load,Crystal.plate,Rec.concat,if_pos hj]
  have e : live x n (1*i+0) false := by simpa using q.arrival
  have u := (transport e v (by unfold Higher.ready;decide +kernel)).2
  have z := follows q.floor (Higher.start (l:=11) q.floor u) 5
  rw [←steps_add,time,show 48*(1*i+0)+(97-false.toNat)+5=48*i+102 by simp] at z
  let s := moves (Range.pack (closeWord 13 word 0 false) 11) 5
  have r : check s 11 false=true ∧ check s 10 false=true := by decide +kernel
  exact ⟨report z (by decide) r.1,report z (by decide) r.2⟩

def priorTime (w : List Nat) (a : Tape) := Lever.beginAt 0 w+(48*value w a+102)

theorem before (w : List Nat) (l : Nat) (a : Tape) (b : a 0=false) :
    read (run (board w l a) (priorTime w a)) (place w a-3)=(false,false) := by
  have q := ready w a
  rw [b] at q
  have d := precursor q
  rw [read,board,
    show place w a-3=↑(priorTime w a)-↑(port 0 w+11:Nat) by
      unfold place priorTime arrival Sweep.beginAt;omega,
    show ↑(priorTime w a)-↑(port 0 w+11:Nat)+(1:Int)=↑(priorTime w a)-↑(port 0 w+10:Nat) by omega,
    Selector.Weighted.tap _ _ _ _ _ (by unfold radius port;omega),
    Selector.Weighted.tap _ _ _ _ _ (by unfold radius port;omega)]
  unfold arm reference at d
  rw [←steps_add] at d
  rw [priorTime,d.1,d.2]

theorem early (b : a 0=false) (l : Nat) (s t : Nat) (v : 2≤s) (j z : Int)
    (d : j≤place w a-↑s+↑t+1) (f : place w a-2+4*↑(2+s+t:Nat)≤z) :
    ¬∀i : Int,j<i → i≤z →
      run (board w l a) (arrival w a+s+t) i=decide ((i-z)%2=0) := by
  intro h
  rw [show arrival w a+s+t=priorTime w a+(2+s+t) by
    unfold arrival priorTime Sweep.beginAt;omega,run_add] at h
  have g := before w l a b
  have g1 : run (board w l a) (priorTime w a) (place w a-3)=false := congrArg Prod.fst g
  have g2 : run (board w l a) (priorTime w a) (place w a-3+1)=false := congrArg Prod.snd g
  rw [rewind (z:=z) (2+s+t) (fun i u a => h i (by omega) (by omega)),decide_eq_false_iff_not] at g1 g2
  omega

theorem everyBreak (b : a 0=false) (h : value w a=power k (2*m+1)) (e : index k<l)
    (t : Nat) (v : t≤6) :
    let y := run (board w l a) (arrival w a+(index k/2+2)+t)
    let p := place w a-↑(index k/2+2:Nat)+↑t
    fires w l a (index k/2+1) ∧
      ∀j z : Int,p≤j → j≤p+1 → j+45≤z → ¬∀i : Int,j<i → i≤z → y i=decide ((i-z)%2=0) := by
  dsimp only
  refine ⟨(interrupt w a b h e).2,?_⟩
  intro j z u f g
  by_cases a6 : 6≤index k
  · exact noDelayedStrip b h e a6 t (by omega) z j u f g
  exact early b l (index k/2+2) t (by omega) j z f (by omega)

end Higher.Lever.Sweep.Patch
end Rule30.Grid.Revisit.Majority
