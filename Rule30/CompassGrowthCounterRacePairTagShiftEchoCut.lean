import Rule30.CompassGrowthCounterRacePairTagShiftEchoReader

/-!
Flip one site on the common characteristic. At each receiving
station all samples before the chosen bit are untouched, including
the gate and every prior latch update. Intervening after a station
has been passed preserves its selected bit as well.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Cut

def crossing (c k j : Nat) := 2*c*k+2*j

def edit (n m c : Nat) (b : Bool) (v : Stream) (j d : Nat) :=
  Payload.Cut.broken (board n m c b v) (Payload.port n m) j d

def altered (n m c : Nat) (b : Bool) (v : Stream) (j d k : Nat) :=
  Payload.Cut.wire (edit n m c b v j d) (station n m c k)

def bitAt (c k d : Nat) (x : Bool) := if d≤delay c*k then !x else x

variable {n m c k g t j d : Nat} {b : Bool} {v f h : Stream}

theorem date (c k j : Nat) : 11*crossing c k j=delay c*k+22*j := by
  rw [crossing,Nat.mul_add,arrival];omega

theorem prior (n m c : Nat) (b : Bool) (v : Stream) (j d k : Nat)
    (l : t≤11*crossing c k j) :
    altered n m c b v j d k t=lanes n m c b v k t := by
  rw [altered,Payload.Cut.wire,edit,Payload.Cut.broken,Guard.splice]
  split
  · rfl
  rename_i p
  rw [lanes,Payload.lane]
  conv => rhs; rw [show t=22*j+1+d+(t-(22*j+1+d)) by omega,run_add]
  apply ((Payload.difference _ _).after _).2
  rw [date] at l
  unfold station;omega

theorem damaged (a : ready n m c b v) (l : k≤2) (p : j≤m) (d : Nat) :
    altered n m c b v j d k (11*crossing c k j+1)=bitAt c k d (v j) := by
  rw [altered,Payload.Cut.wire,edit,Payload.Cut.broken,Guard.splice,date,bitAt]
  by_cases e : d≤delay c*k
  · rw [if_neg (by omega),if_pos e,
      show delay c*k+22*j+1-(22*j+1+d)=delay c*k-d by omega]
    have h := Payload.causal_at (X:=Payload.port n m) (D:=delay c*k)
      (z:=board n m c b v) (t:=22*j+1)
      (a.2 k l _ (by unfold Payload.span;omega) (by unfold Payload.used;omega)) e
    dsimp only at h
    have u : run (board n m c b v) (22*j+1) (Payload.port n m)=v j := by
      have f := raw a (k:=0) (by decide) p
      simpa only [station,Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.add_zero] using f
    rw [u] at h
    exact (by decide : ∀x y : Bool,x≠y → x=(!y)) _ _ h.2
  rw [if_pos (by omega),if_neg e,show delay c*k+22*j+1=delay c*k+(22*j+1) by omega]
  exact raw a l p

theorem sealed (e : ∀t≤11*g,f t=h t) : closed f g=closed h g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [closed,Payload.closed,Payload.closed,e _ (by omega)]
    exact congrArg (· || h (11*g+2)) (ih (fun _ l => e _ (by omega)))

theorem selected (a : ready n m c b v) (l : k≤2) (p : j≤m) (d : Nat) :
    packet (altered n m c b v j d k) (crossing c k j)=some (bitAt c k d (v j)) := by
  have f : closed (altered n m c b v j d k) (crossing c k j)=false := by
    rw [sealed (fun t e => prior n m c b v j d k e),closed,
      (burst a l).seal,decide_eq_false (by unfold crossing;omega)]
  have e : altered n m c b v j d k (11*crossing c k j)=true := by
    rw [prior n m c b v j d k (Nat.le_refl _),crossing,Nat.mul_add,
      show 11*(2*j)=22*j by omega,(burst a l).during _ (by unfold Payload.span;omega)
        (by unfold Payload.used;omega),Payload.message,if_pos (by omega)]
  change Payload.sample _ _ (closed _ _)=_
  rw [Payload.sample,f,if_neg (by decide),e,if_pos rfl,damaged a l p]

theorem quiet_third (a : ready n m c b v) (p : j≤m) (d : Nat) :
    packet (altered n m c b v j d 2) (crossing c 1 j+1)=none := by
  have h := a.1
  unfold room at h
  have e : altered n m c b v j d 2 (11*(crossing c 1 j+1))=false := by
    rw [prior n m c b v j d 2 (by unfold crossing;omega)]
    exact (burst a (k:=2) (by decide)).before _ (by unfold crossing;omega)
  rw [packet,Payload.packet,Payload.sample,e]
  simp

theorem timing (a : ready n m c b v) (j d : Nat) (l : active m c b t)
    (u : t≤stopTime m c) :
    Timely (feed (edit n m c b v j d) n m c) c b t := by
  intro s h
  have p := a.1
  unfold room at p
  have e : Column.nine (Column.column (edit n m c b v j d)) s=
      Column.nine (Column.line (board n m c b v)) s := by
    apply Column.nine_equal
    intro i f
    rw [Column.column,Column.line,Column.column,edit,Payload.Cut.broken,Guard.splice]
    split
    · rfl
    rename_i q
    conv => rhs; rw [show s+i=22*j+1+d+(s+i-(22*j+1+d)) by omega,run_add]
    apply light_cone
    intro y _ g
    unfold stopTime finalGroup at u
    rw [Payload.flip,Growth.replace,if_neg (by unfold Payload.port;omega)]
  change Column.direct false (Column.nine _ _)=_
  rw [e]
  exact clock a.1 v (l.imp_right (by omega))

end Cut

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
