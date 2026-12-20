import Rule30.BobbinRelayRailTwinStageRaceOpposed

/-!
At the two-tick reference frame both ends of the train are present.
Tick one already contains a single cell testing the rear. The next
510 ticks use the same stock to reset the opposite end or transmit it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


structure Joint (x : Tape) (n i j : Nat) (a : Bool) : Prop where
  rear : At x n (train pulse Turn.endMark j)
  ahead : Ahead x n i
  marker : Future (steps x (15*i)) n (Turn.lead a)

def value (i j : Nat) (a : Bool) := if j=0 then 0 else i-(!a).toNat
def tag (j : Nat) (a : Bool) := (j==0) || a

variable {x s : Tape} {n i j : Nat} {a : Bool}

theorem rear (h : Joint (steps x 2) n i j a) :
    state (push x) n=hot ∧ state (push (push x)) n=(if j=0 then hot else cold) := by
  have t : trace (steps x 2) n 2=[if j=0 then hot else cold,hot] := by
    cases j with
    | zero => exact (At.take (a:=[hot,hot]) (b:=Turn.endMark.drop 2) h.rear).1
    | succ j =>
      have u := (At.take (a:=pulse) (b:=train pulse Turn.endMark j) h.rear).1
      exact (At.take (a:=[cold,hot]) (b:=pulse.drop 2) u).1
  rw [trace,steps, RingScan.recover,trace] at t
  exact ⟨(List.cons.inj (List.cons.inj t).2).1,(List.cons.inj t).1⟩

theorem release (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) :
    drop (push x) n=plate s := by
  have e := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at e
  rw [e,(rear h).1,d,supply]
  exact Repeat.fillSend _ _

theorem contact (h : Joint (steps x 2) (n+1) i j a) :
    x n=true ∧ steps x 1 n=(j==0) := by
  obtain ⟨u,v⟩ := rear h
  rw [←forward_tick]
  have q : x n=true := (congrFun (RingScan.recover x) n).symm.trans
    (show (state (push x) (n+1)).bit=true by rw [u];rfl)
  change _ ∧ (state (push (push x)) (n+1)).bit=_
  rw [v]
  cases j <;> exact ⟨q,rfl⟩

private theorem firstFour (l w : Nat) (u v p : Trace) (a b c d e f g h : Carry) :
    examine l w u (a::b::c::d::v) (e::f::g::h::p)=
    examine l w [] (a::b::c::d::v) (e::f::g::h::p) := by rfl

private theorem fresh {y : Tape} {n : Nat} (u : At y n early)
    (v : Future y n (Turn.lead true)) : Primed y n pulse 0 (Turn.lead true) := by
  have cut : early=pulse.take 4++early.drop 4 := by decide +kernel
  rw [cut] at u
  exact ⟨rfl,(At.take (a:=pulse.take 4) (b:=early.drop 4) u).1,rfl,v⟩

theorem reset (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i 0 a) (d : drop x n=supply s) :
    Primed (steps x 512) (n+713) pulse 0 (Turn.lead true) ∧
    drop (steps x 512) (n+713)=s := by
  have e := release h d
  have f : Future (push x) n launch := by
    apply future_cons.mpr
    refine ⟨(rear h).2,?_⟩
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain h.ahead p
  have w : Window (push x) n (711+2) raw.testBit := fun j hj => (congrFun e j).trans (if_pos hj)
  have test : examine 711 raw (trace (push x) n 4) launch (early.reverse ++ Turn.lead true)=true := by
    have z (u : Trace) :
        examine 711 raw u launch (early.reverse ++ Turn.lead true)=
        examine 711 raw [] launch (early.reverse ++ Turn.lead true) := by
      have aa : launch=hot::hot::warm::hot::launch.drop 4 := by decide +kernel
      let m := early.reverse ++ Turn.lead true
      have bb : early.reverse ++ Turn.lead true=cold::hot::warm::hot::m.drop 4 := by decide +kernel
      rw [aa,bb,firstFour]
    rw [z]
    exact check
  obtain ⟨u,v⟩ := Live.split (examine_ok hn w rfl f test)
  have len : early.length=511 := by decide +kernel
  rw [len] at u v
  have r := u
  rw [At,len] at r
  have reduce (x : Tape) (m : Nat) : steps x (1+m)=steps (push x) m := steps_add x 1 m
  rw [show (512:Nat)=1+511 by decide,reduce]
  refine ⟨fresh u v,?_⟩
  change drop (steps (push x) 511) (n+713)=_
  rw [Repeat.before,r,Rec.split,e,plate,Rec.tail,Repeat.packed]

theorem retain (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i (j+1) a) (d : drop x n=supply s) :
    Primed (steps x 512) (n+713) pulse (15*(i-(!a).toNat)) (Turn.lead a) ∧
    drop (steps x 512) (n+713)=s := by
  have e : drop (steps x 2) n=Guard.pad minusBits 713 34 s := by
    have g := Repeat.before (push x) n 1
    change drop (steps x 2) n=fill (state (push (push x)) n) (drop (push x) n) at g
    rw [g,(rear h).2,if_neg (by omega),release h d,←ready]
    exact Repeat.fillSend _ _
  have u : Primed (steps x 2) n pulse (15*i) (Turn.lead a) := by
    have b := (At.take (a:=pulse) (b:=train pulse Turn.endMark j) h.rear).1
    refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) b).1,?_,h.marker⟩
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact h.ahead.1
  have z := (one (p:=false) (s:=Repeat.unscan (train pulse [] 34) s) hn u e).1
  rw [show i+gain false a=i-(!a).toNat+34 by cases a <;> simp [gain,Bool.toNat] <;> omega] at z
  rw [show (512:Nat)=2+510 by decide,steps_add]
  exact Guard.continueAt (r:=34) (by decide) e z

theorem transfer (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) :
    Primed (steps x 512) (n+713) pulse (15*value i j a) (Turn.lead (tag j a)) ∧
    drop (steps x 512) (n+713)=s := by
  cases j with
  | zero => exact reset hn p h d
  | succ j =>
    rw [tag,show (j+1==0)=false by simp,Bool.false_or,value,if_neg (by omega)]
    exact retain hn p h d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
