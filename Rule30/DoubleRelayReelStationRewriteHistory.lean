import Rule30.DoubleRelayReelStationRewriteDetect

/-! One legal substitution at an arbitrary visit. Every subsequent
tape is the new source trajectory. Both all-tick detectors still read
exactly the appending passes, including windows crossing the edit. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open HiddenTile.Holly.Home
open Diagonal.Packets.Spatial
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def replacement (x : Row) (s : Form) (k : Nat) (d : Form) (short : Bool) :=
  edit (s.atStep k) d short (run x (period*k))

def history (x : Row) (s : Form) (k : Nat) (d : Form) (short : Bool) :=
  trial x (replacement x s k d short) (clock k)

def trace (s : Form) (k : Nat) (d : Form) (j : Nat) :=
  if j<k then iterateSource CTS.next s.config j
  else iterateSource CTS.next d.config (j-k)

variable {s d : Form} {x : Row} {i k t : Nat} {b : Bool}

theorem stock :
    ∃a p : Nat,0<p ∧ a+p≤2^(2*period) ∧
      ∀s : Form,∀r j,j≤ -1-(period:Int)-a → s.seed r (j-p)=s.seed r j := by
  obtain ⟨a,p,l,u,w⟩ := Live.periodic (initial .one (fun _ => false)) 1 (by decide) (fun j => rfl)
  refine ⟨a,p,l,by simpa using u,?_⟩
  intro s r j h
  have q := w j (by simpa using h)
  simp only [Form.seed,seed,if_pos (show j<0 by omega),if_pos (show j-(p:Int)<0 by omega)] at q ⊢
  exact q

theorem installAt (g : s.ready x i) (k : Nat) (d : Form) (b : Bool) :
    Slot d (replacement x s k d b) := ⟨s.atStep k,_,_,b,visits g k,rfl⟩

theorem original (g : s.ready x i) (k t : Nat) (b : Bool) :
    history x s k (s.atStep k) b t=run x t := by
  rw [history,trial]
  split
  · rfl
  rw [replacement,unchanged (Live.ready (visits g k)),←run_add _ (period*k) 154,←clock,
    ←run_add,Nat.add_sub_of_le (by omega)]

theorem selected (g : s.ready x i) (k : Nat) (d : Form) (b : Bool) (j : Nat) :
    decode (history x s k d b (clock j))=(trace s k d j).tape := by
  rw [history,trial,trace]
  by_cases h : j<k
  · rw [if_pos h,if_pos (by unfold clock period;omega)]
    exact literal g j
  rw [if_neg h,if_neg (by unfold clock period;omega),
    show clock j-clock k=period*(j-k) by unfold clock period;omega]
  exact loop (installAt g k d b) (j-k)

theorem site (g : s.ready x i) (neq : s.atStep k≠d)
    (l : s.atStep k≠.one ∨ d≠.three) (j : Int) :
    history x s k d true (clock k) j≠run x (clock k) j ↔ j=place (s.atStep k) d := by
  rw [history,trial,if_neg (by omega),Nat.sub_self,run,clock,run_add]
  exact single (Live.ready (visits g k)) neq l j

theorem different (g : s.ready x i) (neq : s.atStep k≠d) (b : Bool) (n : Nat) :
    decode (history x s k d b (clock (k+n)))≠decode (run x (clock (k+n))) := by
  rw [selected g,trace,if_neg (by omega),Nat.add_sub_cancel_left,
      show clock (k+n)=period*k+clock n by unfold clock period;omega,run_add,
      literal (visits g k),source,source]
  exact fun e => neq ((separate d (s.atStep k) n).mp e).symm

private theorem past (g : s.ready x i) (l : t<clock k) :
    observed (history x s k d b) t ↔ watch x t := by
  have same (u : Nat) (r : u<period*k+668) :
      history x s k d b u sensor=run x u sensor := by
    rw [history,trial]
    split
    · rfl
    rw [show run x u=run (run x (clock k)) (u-clock k) by
      rw [←run_add,Nat.add_sub_of_le (by omega)]]
    apply light_cone
    intro j _ h
    rw [replacement,edit,clock,run_add]
    exact outside _ _ _ (by unfold sensor at h;unfold clock at h;omega)
  by_cases z : t+4096≤period*k+668
  · constructor
    · intro w j u
      rw [←same _ (by omega),w j u]
    intro w j u
    rw [same _ (by omega),w j u]
  let v := period*k+658-t
  obtain ⟨u,q⟩ := Nine.high v
  unfold clock at l
  have r : v+u.val<4096 := by unfold v;omega
  have m : run x (t+(v+u.val)) sensor=false := by
    rw [show t+(v+u.val)=period*k+(658+u.val) by unfold v;omega,
      run_add,(Live.ready (visits g k)).blank]
  constructor
  · intro w
    rw [←w _ r,same _ (by unfold v;omega),m] at q
    contradiction
  intro w
  rw [←w _ r,m] at q
  contradiction

theorem ordinary (g : s.ready x i) (t : Nat) :
    watch x t ↔ ∃j,t=moment j ∧ appends (iterateSource CTS.next s.config j) := by
  rw [Live.heard g]
  apply exists_congr
  intro j
  have e := markedAt (visits g j)
  rw [←shifted,Nat.add_zero] at e
  rw [e,source]
  have q : ∀u : Form,(Feed.update u.pair true).1=false ↔ appends u.config :=
    by intro u;unfold appends;cases u <;> decide
  rw [q]

theorem allTicks (g : s.ready x i) (k : Nat) (d : Form) (b : Bool) (t : Nat) :
    let e := ∃j,t=moment j ∧ appends (trace s k d j)
    (observed (history x s k d b) t ↔ e) ∧ (lamp.fires (history x s k d b t) ↔ e) := by
  dsimp only
  by_cases l : t<clock k
  · have q : watch x t ↔ ∃j,t=moment j ∧ appends (trace s k d j) := by
      rw [ordinary g]
      apply exists_congr
      intro j
      apply and_congr_right
      intro h
      rw [trace,if_pos (by unfold moment period at h;unfold clock period at l;omega)]
    rw [past g l,history,trial,if_pos l,Live.equivalent g,q]
    simp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have q : event d u ↔ ∃j,clock k+u=moment j ∧ appends (trace s k d j) := by
    constructor
    · rintro ⟨j,e,w⟩
      refine ⟨k+j,by unfold clock moment period at *;omega,?_⟩
      rw [trace,if_neg (by omega),Nat.add_sub_cancel_left]
      exact w
    rintro ⟨j,e,w⟩
    unfold clock moment period at e
    rw [trace,if_neg (by omega)] at w
    exact ⟨j-k,by unfold period;omega,w⟩
  rw [history,Wire.atTrial,trial,if_neg (by omega),Nat.add_sub_cancel_left,←q]
  exact detector (installAt g k d b) u

theorem heads (g : s.ready x i) (k : Nat) (d : Form) (b : Bool) (t : Nat) :
    observed (history x s k d b) t ↔
    ∃j,t=moment j ∧ history x s k d b (clock j) (-69)=true := by
  rw [(allTicks g k d b t).1]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  rw [appends,←selected g k d b j,decode]
  split
  · simp_all
  split <;> simp_all

end Rule30.DoubleRelay.Reel.Station.Rewrite
