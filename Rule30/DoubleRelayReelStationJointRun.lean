import Rule30.DoubleRelayReelStationJointRead

/-! The two erased bits may be chosen independently on any positive
pass. The all-time window test responds to equality on that pass and
implication on every following pass, including the unedited orbit. -/
namespace Rule30.DoubleRelay.Reel.Station.Joint
open HiddenTile.Holly.Home
open Refrain (flow)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def date (k : Nat) := period*(k+1)+154
def probe (x : Row) (k : Nat) (a b : Bool) :=
  trial x (edit a b (run x (period*(k+1)))) (date k)
def allowed (k : Nat) (a b : Bool) (j : Nat) :=
  j<k ∨ (j=k ∧ a=b) ∨ (k<j ∧ (a=true → b=true))
def event (k : Nat) (a b : Bool) (t : Nat) := ∃j,t=moment (j+1) ∧ allowed k a b j

variable {x : Row} {k t : Nat} {a b c : Bool}

theorem ordinary (x : Row) (k t : Nat) : probe x k true true t=run x t := by
  rw [probe,trial]
  split
  · rfl
  rw [unchanged,←run_add x (period*(k+1)) 154,←date,←run_add,Nat.add_sub_of_le (by omega)]

theorem earlier (x : Row) (k : Nat) (a b : Bool) (t : Nat) (l : t<date k) :
    probe x k a b t=run x t := if_pos l

theorem atDate (x : Row) (k : Nat) (a b : Bool) :
    probe x k a b (date k)=change a b (run x (date k)) := by
  rw [probe,trial,if_neg (by omega),Nat.sub_self,run,date,run_add,edit]

theorem unique (x : Row) (k : Nat) (a b : Bool) (j : Int) :
    probe x k a b (date k) j≠run x (date k) j ↔
      (a=false ∧ j= -72) ∨ (b=false ∧ j= -69) := by
  rw [atDate,only]

theorem direct (g : Live x flow 0 idle true) (k : Nat) (a b : Bool) :
    children (probe x k a b (date k))=[false,true,a,false,false,b,true,false] ∧
    Siren.get (probe x k a b (period*(k+1)+12205))=symbol a b ∧
    probe x k a b (period*(k+2)) 3=(a && !b) ∧
    Routing.Op.LeftEq (probe x k a b (period*(k+2))) (run x (period*(k+2))) := by
  obtain ⟨_,h⟩ := pass g k
  have r := registers a b h
  rw [atDate,date,run_add]
  refine ⟨pins a b h.ready,?_,?_⟩
  · rw [probe,trial,if_neg (by unfold date;omega),
      show period*(k+1)+12205-date k=12051 by unfold date;omega]
    exact receive a b h.ready
  rw [probe,trial,if_neg (by unfold date period;omega),
    show period*(k+2)-date k=12074 by unfold date period;omega,
    show period*(k+2)=period*(k+1)+period by unfold period;omega,run_add]
  exact ⟨r.1,r.2.2.2⟩

private theorem past (g : Live x flow 0 idle true) (l : t<date k) :
    observed (probe x k a b) t ↔ watch x t := by
  have same (s : Nat) (u : s<period*(k+1)+668) :
      probe x k a b s sensor=run x s sensor := by
    rw [probe,trial]
    split
    · rfl
    rw [before _ _ _ _ (by unfold date;omega),←run_add,
      show period*(k+1)+(154+(s-date k))=s by unfold date at *;omega]
  by_cases z : t+4096≤period*(k+1)+668
  · constructor
    · intro d j u
      rw [←same _ (by omega),d j u]
    intro d j u
    rw [same _ (by omega),d j u]
  let v := period*(k+1)+658-t
  obtain ⟨u,d⟩ := Nine.high v
  unfold date at l
  have r : v+u.val<4096 := by unfold v;omega
  have m : run x (t+(v+u.val)) sensor=false := by
    rw [show t+(v+u.val)=period*(k+1)+(658+u.val) by unfold v;omega,
      run_add,(g.again (k+1)).ready.blank]
  constructor
  · intro w
    rw [←w _ r,same _ (by unfold v;omega),m] at d
    contradiction
  intro w
  rw [←w _ r,m] at d
  contradiction

private theorem pastEvent (l : t<date k) : Refrain.event true t ↔ event k a b t := by
  constructor
  · rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl,Or.inl (by unfold moment date period at l;omega)⟩
  rintro ⟨j,e,_⟩
  exact ⟨rfl,j,e⟩

private theorem sameEvent (l : t<12074) :
    event k a b (date k+t) ↔ t=756 ∧ a=b := by
  constructor
  · rintro ⟨j,e,h⟩
    unfold moment date period at e
    unfold allowed at h
    exact ⟨by omega,by rcases h with d|d|d <;> first | omega | exact d.2⟩
  rintro ⟨rfl,h⟩
  exact ⟨k,rfl,Or.inr (Or.inl ⟨rfl,h⟩)⟩

private theorem laterEvent :
    event k a b (date k+(12074+t)) ↔ ∃j,t=moment j ∧ (a=true → b=true) := by
  unfold event allowed date moment period
  constructor
  · rintro ⟨j,e,d⟩
    exact ⟨j-(k+1),by omega,by rcases d with d|d|d <;> first | omega | exact d.2⟩
  rintro ⟨j,e,d⟩
  exact ⟨k+1+j,by omega,Or.inr (Or.inr ⟨by omega,d⟩)⟩

private theorem later (g : Live x flow (k+1) (c,true) c) (a b : Bool) (j : Nat) :
    marked (returned a b x) j ↔ (a=true → b=true) := by
  have h := written a b g
  rw [show flow (k+1)=false by simp [flow]] at h
  rw [lock h (fun n l => by simp [flow,show n≠0 by omega])]
  cases a <;> cases b <;> decide

theorem exactStarts (g : Live x flow 0 idle true) (k : Nat) (a b : Bool) (t : Nat) :
    (observed (probe x k a b) t ↔ event k a b t) ∧
    (lamp.fires (probe x k a b t) ↔ event k a b t) := by
  by_cases l : t<date k
  · rw [earlier x k a b t l,past g l,g.equivalent,Refrain.alarm g,pastEvent (a:=a) (b:=b) l]
    simp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  obtain ⟨_,v⟩ := pass g k
  rw [probe,Wire.atTrial,trial,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases e : u<12074
  · rw [sameEvent e,heard a b v _ e,detected a b v _ e]
    simp
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [laterEvent,Wire.resume,run_add,←returned,(written a b v).equivalent,
    (written a b v).heard]
  simp only [later v,iff_self,and_self]

theorem response (g : Live x flow 0 idle true) (k : Nat) (a b : Bool) (j : Nat) :
    observed (probe x k a b) (moment (j+1)) ↔ allowed k a b j := by
  rw [(exactStarts g k a b _).1]
  constructor
  · rintro ⟨z,e,d⟩
    rwa [show j=z by unfold moment period at e;omega]
  exact fun d => ⟨j,rfl,d⟩

theorem compare (g : Live x flow 0 idle true) (k : Nat) (a b : Bool) :
    (observed (probe x k a b) (moment (k+1)) ↔ a=b) ∧
    (∀j,k<j → (observed (probe x k a b) (moment (j+1)) ↔ (a=true → b=true))) := by
  rw [response g]
  refine ⟨by simp [allowed],?_⟩
  intro j l
  rw [response g]
  simp [allowed,l,Nat.not_lt_of_ge (Nat.le_of_lt l),Nat.ne_of_gt l]

end Rule30.DoubleRelay.Reel.Station.Joint
