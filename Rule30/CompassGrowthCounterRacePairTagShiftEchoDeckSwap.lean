import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckCut

/-!
At the common row replace just the live strip by the live
strip of another unedited run at the same geometry. All sites
through Y+10 stay unchanged. Above the front both rows are
blank. The clock sees its original trajectory through both
alarms or for all time on the continuing branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck

def top (n m c : Nat) := Payload.port n m+↑(meet m c)
def replacement (n m c : Nat) (b : Bool) (v w : Stream) : Row :=
  fun q => if top n m c-↑(Payload.span m)<q then run (board n m c b w) (meet m c) q
    else run (board n m c b v) (meet m c) q

def swap (n m c : Nat) (b : Bool) (v w : Stream) :=
  Guard.splice (run (board n m c b v)) (meet m c) (replacement n m c b v w)

variable {n m c t : Nat} {b : Bool} {v w : Stream} {q : Int}

theorem limited (a : room n m c) (b : Bool) (v w : Stream)
    (l : q≤station n m c 1+10 ∨ top n m c<q) :
    replacement n m c b v w q=run (board n m c b v) (meet m c) q := by
  unfold replacement
  split
  · rename_i p
    have h : Payload.port n m+↑(meet m c)<q := by
      unfold top at l p
      unfold station at l
      unfold meet Payload.span at *
      omega
    rw [Payload.outside (Echo.blank a b v) _ _ h,Payload.outside (Echo.blank a b w) _ _ h]
  rfl

theorem same (n m c : Nat) (b : Bool) (v w : Stream) (t : Nat) (q : Int)
    (l : q+↑t≤44*↑(block n)+256) :
    swap n m c b v w t q=run (board n m c b v) t q := by
  rw [swap,Guard.splice]
  split
  · rfl
  rename_i p
  conv => rhs;rw [show t=meet m c+(t-meet m c) by omega,run_add]
  apply light_cone
  intro i _ u
  rw [replacement,if_neg (by unfold top Payload.port;omega)]

theorem remains (a : room n m c) (v w : Stream) :
    Cancel.Held (run (replacement n m c true v w) 5) 0 ∧
    Cancel.Held (run (board n m c true v) (meet m c+5)) 0 := by
  have h := secure (high a v) (22*m+11)
  rw [←run_add,show delay c+7+(22*m+11)=meet m c+5 by unfold meet;omega,
    show (22*m+11)%11=0 by omega] at h
  have e (q : Int) (l : q≤14) :
      run (replacement n m c true v w) 5 q=run (board n m c true v) (meet m c+5) q := by
    rw [run_add]
    apply light_cone
    intro i _ u
    exact limited a _ _ _ (.inl (by unfold station Payload.port;omega))
  refine ⟨⟨?_,?_⟩,h⟩
  · intro i p
    rw [e i (by omega)]
    exact h.1 i p
  rw [Center.words_equal (y:=run (board n m c true v) (meet m c+5))
    (fun i p => e _ (by omega))]
  exact h.2

theorem steady {z : Row} (h : Cancel.Held z 0) (t : Nat) : Cancel.Held (run z t) (t%11) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,show (t+1)%11=(t%11+1)%11 by omega]
    exact ih.tick (by omega)

theorem clock_site (a : room n m c) (v w : Stream) (h : b=true ∨ t≤stopTime m c+11) :
    Column.column (swap n m c b v w) t=Column.line (board n m c b v) t := by
  by_cases l : t≤stopTime m c+11
  · exact same _ _ _ _ _ _ _ _ (by unfold room at a;unfold stopTime finalGroup at l;omega)
  have u := h.resolve_right l
  subst b
  have p : meet m c+8≤t := by unfold room at a;unfold stopTime finalGroup at l;unfold meet delay;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show meet m c+5≤t by omega)
  have e := remains a v w
  rw [Column.column,Column.line,Column.column,swap,Guard.splice,if_neg (by omega),
    show meet m c+5+i-meet m c=5+i by omega,run_add,
    run_add _ (meet m c+5) i,Column.final_period (steady e.1) (by omega),
    Column.final_period (steady e.2) (by omega)]

theorem timely (a : room n m c) (v w : Stream) (h : active m c b t) :
    Timely (feed (swap n m c b v w) n m c) c b t := by
  intro u l
  change Column.direct false (Column.nine _ _)=_
  have p : Column.nine (Column.column (swap n m c b v w)) u=
      Column.nine (Column.line (board n m c b v)) u := by
    apply Column.nine_equal
    intro i e
    exact clock_site a v w (h.imp_right (by omega))
  rw [p]
  exact clock a v (h.imp_right (by omega))

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
