import Rule30.TrackChimeFrostRank

/-! An ordered stream of active contacts. Changing the number
of inactive rays between successive ranks preserves all messages
and all alarms, at every ordinary trial n. -/
namespace Rule30.TrackChime.Frost
open Slate (Cell Message)
open Divider (Wire)
set_option Elab.async false
set_option maxHeartbeats 500000

def blankCell (p : CTS.Program) : Cell p := (⟨0,Snap.nonzero p⟩,none)

structure Net (p : CTS.Program) (K : Nat) where
  address : Nat → Nat
  cell : Nat → Nat → Cell p
  msg : Nat → Nat → Message p
  gate : Nat → Wire
  fire : Nat → Wire
  increasing : ∀i j,i<j → address i<address j
  zero : ∀j,cell j 0=blankCell p
  signal : ∀j n,gate j n=true ↔ At K address j n
  next : ∀j n,Slate.advance (cell j n) (msg j n) (gate j n)=
    (cell j (n+1),msg (j+1) n,fire j n)

variable {p : CTS.Program} {K : Nat} (x y : Net p K)

theorem bypass (s : Cell p) (m : Message p) (h : s.2=none) :
    (Slate.advance s m false).1.2=none ∧ (Slate.advance s m false).2=(m,false) := by
  rcases s with ⟨c,e⟩
  rcases m with ⟨a,b⟩
  change e=none at h
  subst e
  cases a <;> simp [Slate.advance]

theorem idle (j : Nat) (h : ∀r,j≠x.address r) :
    x.msg (j+1)=x.msg j ∧ ∀n,x.fire j n=false := by
  have g (n : Nat) : x.gate j n=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨r,_,v,_⟩ := (x.signal _ _).mp a
    exact h _ v
  have v (n : Nat) : (x.cell j n).2=none := by
    induction n with
    | zero => rw [x.zero];rfl
    | succ n ih =>
      have b := (bypass _ (x.msg j n) ih).1
      rw [←g n,x.next] at b
      exact b
  have r (n : Nat) : x.msg (j+1) n=x.msg j n ∧ x.fire j n=false := by
    have b := (bypass _ (x.msg j n) (v n)).2
    have z := x.next j n
    rw [g] at z
    rw [z] at b
    exact Prod.mk.inj b
  exact ⟨funext (fun n => (r n).1),fun n => (r n).2⟩

theorem flow (i j : Nat) (l : i≤j) (h : ∀m,i≤m → m<j → ∀r,m≠x.address r) :
    x.msg j=x.msg i := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b]
    rw [(idle x j (h _ (by omega) (by omega))).1,ih (by omega) (fun m a t => h _ a (by omega))]

theorem one (r : Nat) :
    x.msg (x.address (r+1))=x.msg (x.address r+1) := by
  apply flow x _ _ (x.increasing r (r+1) (Nat.lt_succ_self _))
  intro j l b i e
  by_cases k : i=r
  · rw [k] at e;omega
  by_cases z : i=r+1
  · rw [z] at e;omega
  by_cases f : i<r
  · have := x.increasing _ _ f;omega
  have := x.increasing (r+1) i (by omega)
  omega

theorem first : x.msg (x.address 0)=x.msg 0 := by
  apply flow x _ _ (Nat.zero_le _)
  intro j _ b i e
  by_cases k : i=0
  · rw [k] at e;omega
  have := x.increasing 0 i (by omega)
  omega

theorem gateAt (r n : Nat) :
    x.gate (x.address r) n=true ↔ ∃b,n=2^(K+r)*b ∧ b%2=1 := by
  rw [x.signal]
  constructor
  · rintro ⟨s,b,g,e,v⟩
    have z : r=s := by
      by_cases t : r<s
      · have := x.increasing _ _ t;omega
      by_cases t : s<r
      · have := x.increasing _ _ t;omega
      omega
    rw [z]
    exact ⟨_,e,v⟩
  exact fun ⟨b,g,e⟩ => ⟨r,b,rfl,g,e⟩

theorem nextAt (r : Nat) (h : x.msg (x.address r)=y.msg (y.address r)) :
    x.msg (x.address r+1)=y.msg (y.address r+1) ∧ x.fire (x.address r)=y.fire (y.address r) := by
  have f (n : Nat) : x.gate (x.address r) n=y.gate (y.address r) n :=
    Bool.eq_iff_iff.mpr ((gateAt x r n).trans (gateAt y r n).symm)
  have b (n : Nat) : x.cell (x.address r) n=y.cell (y.address r) n := by
    induction n with
    | zero => rw [x.zero,y.zero]
    | succ n ih =>
      have v := x.next (x.address r) n
      rw [ih,h,f,y.next] at v
      exact (congrArg Prod.fst v).symm
  have v (n : Nat) : (x.msg (x.address r+1) n,x.fire (x.address r) n)=
      (y.msg (y.address r+1) n,y.fire (y.address r) n) := by
    have z := x.next (x.address r) n
    rw [b,h,f,y.next] at z
    exact (congrArg Prod.snd z).symm
  exact ⟨funext (fun n => congrArg Prod.fst (v n)),funext (fun n => congrArg Prod.snd (v n))⟩

theorem equal (h : x.msg 0=y.msg 0) (r : Nat) :
    x.fire (x.address r)=y.fire (y.address r) := by
  have v : x.msg (x.address r)=y.msg (y.address r) := by
    induction r with
    | zero => rw [first,first y,h]
    | succ r ih => rw [one,one y,(nextAt x y r ih).1]
  exact (nextAt x y r v).2

theorem forward (h : x.msg 0=y.msg 0) (n : Nat) (g : ∃j,x.fire j n=true) :
    ∃j,y.fire j n=true := by
  obtain ⟨j,a⟩ := g
  by_cases t : ∃r,j=x.address r
  · obtain ⟨r,z⟩ := t
    exact ⟨y.address r,by rw [←equal x y h,←z,a]⟩
  rw [(idle x j (fun r e => t ⟨r,e⟩)).2] at a
  contradiction

end Rule30.TrackChime.Frost
