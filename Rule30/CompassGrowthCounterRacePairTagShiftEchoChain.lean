import Rule30.CompassGrowthCounterRacePairTagShiftEchoCut

/-!
Read all three corresponding words on one edited trajectory.
Editing the initial sample changes all three. Editing between
the first two samples changes only the two returns. Editing
between returns changes just the final one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Cut

def target (c j : Nat) := crossing c 2 j-1

def Reads (f : Feed) (c j : Nat) (b x y z : Bool) :=
  report f (11*crossing c 0 j)=some (C x) ∧
  report f (11*crossing c 1 j)=some (showWord b (U y)) ∧
  report f (11*target c j)=some (showWord b (V z))

variable {n m c j : Nat} {b : Bool} {v : Stream}

theorem dates (a : room n m c) (p : j≤m) :
    11*crossing c 0 j=22*j ∧ 11*crossing c 1 j=delay c+22*j ∧
    11*target c j+11=delay c*2+22*j ∧ 11*target c j<stopTime m c := by
  unfold room at a
  unfold target crossing stopTime finalGroup delay
  omega

theorem early (a : ready n m c b v) (p : j≤m) (d : Nat) :
    packet (altered n m c b v j d 1) (crossing c 0 j)=none ∧
      packet (altered n m c b v j d 2) (crossing c 0 j+1)=none := by
  have h := a.1
  unfold room at h
  have e : altered n m c b v j d 1 (11*crossing c 0 j)=false := by
    rw [prior n m c b v j d 1 (by unfold crossing;omega)]
    exact (burst a (k:=1) (by decide)).before _ (by unfold crossing;omega)
  have q : altered n m c b v j d 2 (11*(crossing c 0 j+1))=false := by
    rw [prior n m c b v j d 2 (by unfold crossing;omega)]
    exact (burst a (k:=2) (by decide)).before _ (by unfold crossing;omega)
  simp [packet,Payload.packet,Payload.sample,e,q]

theorem chain (a : ready n m c b v) (p : j≤m) (d : Nat) :
    Reads (feed (edit n m c b v j d) n m c) c j b
      (bitAt c 0 d (v j)) (bitAt c 1 d (v j)) (bitAt c 2 d (v j)) := by
  have h := a.1
  unfold room at h
  have f (g : Nat) (l : 11*g<stopTime m c) :
      report (feed (edit n m c b v j d) n m c) (11*g)=some (decode
        (altered n m c b v j d 0) (altered n m c b v j d 1)
        (altered n m c b v j d 2) g (turn c b (11*g))) :=
    boundary_report (timing a j d (.inr l) (by omega))
  have k := dates a.1 p
  unfold delay at k
  refine ⟨?_,?_,?_⟩
  · rw [f _ (by omega),decode,(early a p d).1,(early a p d).2,
      selected a (k:=0) (by decide) p]
    rfl
  · rw [f _ (by omega),decode,quiet_third a p d,selected a (k:=1) (by decide) p,
      turn,decide_eq_true (by unfold delay;omega),Bool.and_true]
    rfl
  rw [f _ (by omega),decode,show target c j+1=crossing c 2 j by unfold target crossing;omega,
    selected a (k:=2) (by decide) p,turn,decide_eq_true (by unfold delay;omega),Bool.and_true]
  rfl

theorem ordinary_chain (a : ready n m c b v) (p : j≤m) :
    Reads (feed (run (board n m c b v)) n m c) c j b (v j) (v j) (v j) := by
  have h := a.1
  unfold room at h
  have f (g : Nat) (l : 11*g<stopTime m c) :
      report (feed (run (board n m c b v)) n m c) (11*g)=some (want c m b v g) := by
    rw [all_ticks a (.inr l),if_pos (by omega),show 11*g/11=g by omega]
  have k := dates a.1 p
  unfold delay at k
  refine ⟨?_,?_,?_⟩
  · rw [f _ (by omega),want,crossing,if_pos (by omega),if_pos (by omega),
      show (2*c*0+2*j)/2=j by omega,initialLeft,if_pos p]
  · rw [f _ (by omega),want,crossing,if_neg (by omega),Nat.mul_one,Nat.add_sub_cancel_left,
      letter,if_pos (by omega),if_pos (by omega),show 2*j/2=j by omega]
  rw [f _ (by omega),want,target,crossing,if_neg (by omega),letter,if_neg (by omega),
    if_pos (by omega),show (2*c*2+2*j-1-2*c-(2*c-1))/2=j by omega]

theorem first_leg (a : ready n m c b v) (p : j≤m) {d : Nat}
    (l : 0<d) (u : d≤delay c) :
    Reads (feed (edit n m c b v j d) n m c) c j b (v j) (!v j) (!v j) := by
  have f := chain a p d
  rw [bitAt,bitAt,bitAt,if_neg (by omega),if_pos (by omega),if_pos (by omega)] at f
  exact f

theorem second_leg (a : ready n m c b v) (p : j≤m) {d : Nat}
    (l : delay c<d) (u : d≤delay c*2) :
    Reads (feed (edit n m c b v j d) n m c) c j b (v j) (v j) (!v j) := by
  have f := chain a p d
  rw [bitAt,bitAt,bitAt,if_neg (by omega),if_neg (by omega),if_pos (by omega)] at f
  exact f

end Cut

theorem arbitrary (m : Nat) (b : Bool) (v : Stream) :
    let c := pairsFor m
    let n := scaleFor m
    let f := feed (run (board n m c b v)) n m c
    (∀t,active m c b t → report f t=
      if t%11=0 then some (want c m b v (t/11)) else none) ∧
    (∀j≤m,Cut.Reads f c j b (v j) (v j) (v j)) ∧
    (Halts CTS.next CTS.halted (CTS.initial program (input c m b v)) ↔
      Column.sounds (Column.line (board n m c b v))) :=
  ⟨fun _ h => all_ticks (setup (fits m) b v) h,
    fun _ p => Cut.ordinary_chain (setup (fits m) b v) p,verdict (fits m).1 b v⟩

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
