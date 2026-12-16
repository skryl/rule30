import Rule30.DoubleRelayBobbinTrackPulseGap

/-! Keep the receiver active between distinct questions. A single
short spacing announces each question. All other primary spacings
are one tick longer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
open Plan
set_option Elab.async false

def anchor : Nat → Nat
  | 0 => 0
  | i+1 => anchor i + 18 + 19*(i+1)

def probe (i : Nat) := anchor i + 18

def group (i t : Nat) := t=anchor i ∨ ∃j,j≤i ∧ t=probe i+19*j

def request (t : Nat) :=
  (List.range (t+1)).any (fun i => (t == anchor i) ||
    (List.range (i+1)).any (fun j => t == probe i+19*j))

theorem height (i : Nat) : i≤anchor i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [anchor]; omega

theorem monotone {i j : Nat} (h : i≤j) : anchor i≤anchor j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · simp [e]
    have := ih (by omega)
    rw [anchor]
    omega

theorem limits {i t : Nat} (a : group i t) :
    anchor i≤t ∧ t+19≤anchor (i+1) := by
  rw [anchor]
  unfold group probe at a
  rcases a with rfl|⟨j,h,e⟩ <;> omega

theorem asked (t : Nat) : request t=true ↔ ∃i,group i t := by
  simp only [request,List.any_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  rintro ⟨i,e⟩
  exact ⟨i,Nat.le_trans (height i) (limits e).1,e⟩

theorem groups {i j s t : Nat} (a : group i s) (b : group j t) (l : i<j) :
    s+19≤t := Nat.le_trans (limits a).2 (Nat.le_trans (monotone l) (limits b).1)

theorem narrow {s t : Nat} (a : request s=true) (b : request t=true)
    (l : s<t) (u : t<s+19) : ∃i,s=anchor i ∧ t=probe i := by
  obtain ⟨i,p⟩ := (asked _).mp a
  obtain ⟨j,q⟩ := (asked _).mp b
  by_cases c : i<j
  · have := groups p q c
    omega
  by_cases d : j<i
  · have := groups q p d
    omega
  have z : j=i := by omega
  subst j
  refine ⟨i,?_⟩
  unfold group probe at p q
  unfold probe
  rcases p with rfl|⟨k,_,e⟩ <;> rcases q with rfl|⟨m,_,v⟩ <;> omega

def plan : Plan where
  ask := request
  pair := true
  apart := by
    intro s t a b l
    by_cases z : t<s+19
    · obtain ⟨i,rfl,rfl⟩ := narrow a b l z
      exact Nat.le_refl _
    omega

theorem base (i : Nat) : plan.ask (anchor i)=true :=
  (asked _).mpr ⟨i,Or.inl rfl⟩

theorem sent (i : Nat) : plan.ask (probe i)=true :=
  (asked _).mpr ⟨i,Or.inr ⟨0,Nat.zero_le _,by simp⟩⟩

def call (X : Nat → Row) (t : Nat) :=
  first X t ∧ ∃s,t=s+18 ∧ first X s

def read (X : Nat → Row) (u : Nat) :=
  last X u ∧ ∃t,call X t ∧ (u=t ∨ u=t+8)

def date (X : Nat → Row) (i : Nat) := plan.arrive X (probe i)

variable {X : Nat → Row} {x : Row}

theorem calls (f : plan.Follows X) (g : plan.Installed (X 0)) (t : Nat) :
    call X t ↔ ∃i,t=probe i := by
  constructor
  · rintro ⟨a,s,rfl,b⟩
    obtain ⟨i,_,e⟩ := narrow ((f.opening g _).mp b) ((f.opening g _).mp a) (by omega) (by omega)
    exact ⟨i,e⟩
  rintro ⟨i,rfl⟩
  exact ⟨(f.opening g _).mpr (sent i),anchor i,rfl,(f.opening g _).mpr (base i)⟩

theorem dates (f : plan.Follows X) (g : plan.Installed (X 0)) (u : Nat) :
    read X u ↔ ∃i,u=date X i := by
  constructor
  · rintro ⟨e,t,a,m⟩
    obtain ⟨i,rfl⟩ := (calls f g t).mp a
    refine ⟨i,?_⟩
    rw [date,arrive]
    rcases m with rfl|rfl
    · have v := mt (f.again g (sent i)).mpr e.2
      rw [if_neg (by simpa using v)]
    · have v := (f.again g (sent i)).mp e.1
      rw [if_pos (by simpa using v)]
  rintro ⟨i,rfl⟩
  refine ⟨(f.closing g _).mpr ⟨_,sent i,rfl⟩,_,(calls f g _).mpr ⟨i,rfl⟩,?_⟩
  rw [date,arrive]
  split <;> simp

theorem gaps (X : Nat → Row) (i : Nat) :
    date X i + 19*i+29≤date X (i+1) ∧
    date X (i+1)≤date X i + 19*i+45 := by
  have a := plan.bounds X (probe i)
  have b := plan.bounds X (probe (i+1))
  unfold date
  unfold probe at a b ⊢
  rw [anchor] at b ⊢
  omega

theorem forever (X : Nat → Row) (d : Nat) :
    ∀i,d≤i → date X i+d<date X (i+1) := by
  intro i l
  have := (gaps X i).1
  omega

theorem heard (g : plan.Installed x) (i : Nat) :
    call (run x) (probe i) ∧
    run x (probe i+2) 3=data (run x (probe i)) ∧
    run x (probe i+3) 2=data (run x (probe i)) ∧
    read (run x) (date (run x) i) := by
  have h := ordinary plan x
  obtain ⟨_,u,v⟩ := gate g (sent i)
  exact ⟨(calls h g _).mpr ⟨_,rfl⟩,u,v,(dates h g _).mpr ⟨_,rfl⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
