import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepFront
import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepEmpty
import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepFull

/-!
At the same reference tick the zero test has changed the other
count while preserving the tested quantity as a distinct number
of complete pulse periods. The two markers differ before the
next complete period, so the offsets are exact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x s : Tape} {n i j : Nat} {a b : Bool}

theorem preserve (h : At x n (train pulse (marker b) (j+2)))
    (e : At (steps x 120) n length8) :
    At (steps x 120) n (train pulse (marker b) (j+10)) := by
  have cat (r : Nat) : train pulse (marker b) (r+(j+2)) =
      train pulse [] r ++ train pulse (marker b) (j+2) := by
    induction r with
    | zero => simp [train]
    | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  rw [show j+10=8+(j+2) by omega,cat]
  exact e.extend (by rw [show length8.length=120 by decide +kernel,reverse_cancel];exact h)

theorem clear (hn : 2≤n) (p : 0<i) (h : Joint x n i 0 a) (d : drop x n=port true s) :
    Pair (steps x 120) (n+174) (Turn.lead false) (marker true) 0 10 ∧
    drop (steps x 120) (n+174)=s := by
  have f : Future x n (train pulse [] 1).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain h.ahead p
  have w : Window x n (172+2) (gate true).testBit := fun r l => (congrFun d r).trans (if_pos l)
  have t : examine 172 (gate true) (trace x n 4) (train pulse [] 1).reverse
      (length8.reverse ++ Turn.lead false)=true := by
    have z (u : Trace) :
        examine 172 (gate true) u (train pulse [] 1).reverse (length8.reverse ++ Turn.lead false)=
        examine 172 (gate true) [] (train pulse [] 1).reverse (length8.reverse ++ Turn.lead false) := by rfl
    rw [z]
    exact low
  obtain ⟨u,m⟩ := Live.split (examine_ok hn w rfl f t)
  have r : trace (steps x 120) (n+174) 120=length8 := u
  have fresh {y : Tape} {k : Nat} (z : At y k length8) (l : Future y k (Turn.lead false)) :
      Primed y k pulse 0 (Turn.lead false) :=
    ⟨rfl,(At.take (a:=pulse.take 4) (b:=length8.drop 4) z).1,rfl,l⟩
  refine ⟨⟨fresh u m,preserve (j:=0) (throughEmpty h.rear w) u⟩,?_⟩
  rw [Repeat.before,r,Rec.split,d,port,Guard.pad,Rec.tail,length8,Repeat.packed]

theorem retain (hn : 2≤n) (h : Joint x n i (j+1) a) (d : drop x n=port false s) :
    Pair (steps x 120) (n+174) (Turn.lead false) (marker false) i (j+1+10) ∧
    drop (steps x 120) (n+174)=s := by
  have w : Window x n 174 (gate false).testBit := fun r l => (congrFun d r).trans (if_pos l)
  have v : Primed x n pulse (15*i) (Turn.lead a) := by
    have b := (At.take (a:=pulse) (b:=train pulse Turn.endMark j) h.rear).1
    refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) b).1,?_,h.marker⟩
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact h.ahead.1
  have g := throughFront hn v w
  obtain ⟨f,z⟩ := Guard.continueAt (r:=8) (by decide) d g
  have q := Renew.prefixTrain (r:=8) (AndWave.exactFront g) (by omega)
  exact ⟨⟨f,preserve (throughFull h.rear w) q⟩,z⟩

theorem both (hn : 2≤n) (p : 0<i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=stock s) :
    Pair (steps x 122) (n+174) (Turn.lead false) (marker (j==0)) (result i j) (j+10) ∧
    drop (steps x 122) (n+174)=s := by
  have e := select h d
  rw [show (122:Nat)=2+120 by decide,steps_add]
  cases j with
  | zero => exact clear hn p h e
  | succ j =>
    rw [show (j+1==0)=false by simp] at e ⊢
    rw [result,if_neg (by omega)]
    exact retain hn h e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
