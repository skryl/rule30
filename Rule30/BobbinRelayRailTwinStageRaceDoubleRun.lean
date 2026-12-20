import Rule30.BobbinRelayRailTwinStageRaceDouble

/-!
At the common reference tick 13, a two-ended front/rear profile
suffices to route the whole front count. Only the first thirteen
past trits of the rear are required. The stock is literally identical.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x s : Tape} {n i j : Nat} {b c : Bool}

def result (i j : Nat) (b : Bool) := if j=0 then 0 else i+(!b).toNat
def marker (j : Nat) (b : Bool) := (j==0) || b

theorem reset (hn : 2≤n) (p : 2≤i)
    (h : Primed (steps x 13) n pulse (15*i) (Turn.lead b))
    (q : trace (steps x 13) n 13=Stage.before) (d : drop x n=supply s) :
    Primed (steps x 508) (n+713) pulse 0 (Turn.lead true) ∧
    drop (steps x 508) (n+713)=s := by
  have initial : Future x n Stage.before.reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact q
  have next : Future (steps x 13) n (train pulse [] 2).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain (AndWave.exactFront h) p
  have f : Future x n launch := initial.join next
  have w : Window x n (711+2) raw.testBit := fun j hj => (congrFun d j).trans (if_pos hj)
  have test : examine 711 raw (trace x n 4) launch (early.reverse ++ Turn.lead true)=true := by
    have e (u : Trace) :
        examine 711 raw u launch (early.reverse ++ Turn.lead true)=
        examine 711 raw [] launch (early.reverse ++ Turn.lead true) := by rfl
    rw [e]
    exact check
  obtain ⟨u,v⟩ := Live.split (examine_ok hn w rfl f test)
  have r : trace (steps x 508) (n+713) 508=early := u
  refine ⟨⟨rfl,?_,rfl,v⟩,?_⟩
  · exact (At.take (a:=pulse.take 4) (b:=early.drop 4) u).1
  rw [Repeat.before,r,Rec.split,d,supply,Rec.tail,Repeat.packed]

theorem pass (hn : 2≤n) (h : Primed (steps x 13) n pulse (15*i) (Turn.lead b))
    (q : trace (steps x 13) n 13=regular) (d : drop x n=supply s) :
    Primed (steps x 508) (n+713) pulse (15*(i+(!b).toNat)) (Turn.lead b) ∧
    drop (steps x 508) (n+713)=s := by
  have e : drop (steps x 13) n=Guard.pad plusBits 713 33 s := by
    rw [Repeat.before,q,d,←ready,Repeat.packed]
  have z := (one (p:=true) (s:=Repeat.unscan (train pulse [] 33) s) hn h e).1
  rw [show i+gain true b=i+(!b).toNat+33 by cases b <;> rfl] at z
  rw [show (508:Nat)=13+495 by decide,steps_add]
  exact Guard.continueAt (r:=33) (by decide) e z

theorem control (hn : 2≤n) (p : 2≤i)
    (h : Primed (steps x 13) n pulse (15*i) (Turn.lead b))
    (q : trace (steps x 13) n 13=if j=0 then Stage.before else regular)
    (d : drop x n=supply s) :
    Primed (steps x 508) (n+713) pulse (15*result i j b) (Turn.lead (marker j b)) ∧
    drop (steps x 508) (n+713)=s := by
  cases j with
  | zero => exact reset hn p h q d
  | succ j =>
    rw [marker,show (j+1==0)=false by simp,Bool.false_or,result,if_neg (by omega)]
    exact pass hn h q d

theorem transfer (hn : 2≤n) (p : 2≤i)
    (h : Stage.Pair (steps x 13) n (Turn.lead b) (Stage.rear c) i j)
    (d : drop x n=supply s) :
    Primed (steps x 508) (n+713) pulse (15*result i j b) (Turn.lead (marker j b)) ∧
    drop (steps x 508) (n+713)=s := by
  apply control hn p h.forward _ d
  cases j with
  | zero => exact (At.take (a:=Stage.before) (b:=Stage.tail c) h.backward).1
  | succ j =>
    have q := (At.take (a:=pulse) (b:=train pulse (Stage.rear c) j) h.backward).1
    exact (At.take (a:=regular) (b:=pulse.drop 13) q).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Double
