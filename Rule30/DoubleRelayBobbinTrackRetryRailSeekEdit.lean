import Rule30.DoubleRelayBobbinTrackRetryRailSeekHold

/-! A single-site change at emission inverts both readings of the
discovery pair. The reader finds the same block and receives the
opposite bit. On the late decision this changes the command verdict
itself between low and empty, wherever the first bit permits it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Double (simple)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "A" => Double.reg p simple F
local notation "T" => Sparse.Single.record p 0 w
local notation "M" => Double.measure p simple F
local notation "R" => memory p F
local notation "D" => Queue.Diagonal.date p

theorem earlier {j : Nat} {C : Column} (h : ∀t,t<block p (j+2) → C t=F t) :
    Hold.state p (Hold.window p C) j=R (j+2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have z := ih (fun t l => h t (Nat.lt_trans l (increasing p (by omega))))
    rw [Hold.state,z,Hold.bridge p _ _ (always p w (by omega))]
    have u : ∀t,block p (j+2)≤t → t<block p (j+2+1) → C t=F t :=
      fun t _ l => h t l
    rw [step,seen,local_pair p u]
    rfl

variable (n : Nat) (c : Channel)
local notation "I" => index (3*n) c
local notation "K" => D I
local notation "Y" => changed p w n c
local notation "B" => Double.time p simple n (A n) c

theorem target (valid : c=.head ∨ c=.late) :
    (R K).value=T n ∧ (R K).channel=c ∧ (R K).rank=I := by
  rcases valid with rfl|rfl
  · change (R (D (3*n+1))).value=T n ∧ _
    simp only [index,(stage p w n).2.1,head_rank]
    exact ⟨trivial,rfl,trivial⟩
  simp only [index,(stage p w n).2.2,late_rank]
  exact ⟨trivial,rfl,trivial⟩

theorem detected (valid : c=.head ∨ c=.late) : seen p F K (R K)=some (F B) := by
  obtain ⟨a,b,r⟩ := target p w n c valid
  rw [seen,a,b,r,time,found]
  rfl

theorem used (l : w.length≤n) (need : c=.head ∨
    (c=.late ∧ F (Double.time p simple n (A n) .head)=true)) :
    let e := Sparse.emission p w n c
    let i := Sparse.site p w n c
    let a := first p K (R K).rank (phase p (R K).value (R K).channel)
    e<a ∧ site p a=i+↑(a-e:Nat) ∧ F a=run X e i ∧ Y a=(!F a) := by
  have valid : c=.head ∨ c=.late := need.imp_right And.left
  obtain ⟨a,b,r⟩ := target p w n c valid
  simp only [a,b,r,time]
  exact Double.received w (Double.available p) l c need

theorem inverted (valid : c=.head ∨ c=.late) (l : w.length≤n) : seen p Y K (R K)=some (!F B) := by
  have z := detected p w n c valid
  have h := (Queue.Diagonal.budget p I).1
  rw [seen,(target p w n c valid).2.2,probe,if_pos h] at z ⊢
  obtain ⟨a,b,d⟩ := inside p h (phase p (R K).value (R K).channel)
  rw [flips p w n c l _ a (Nat.lt_trans b d),
    flips p w n c l _ (Nat.le_of_lt (Nat.lt_of_le_of_lt a b)) d]
  dsimp only at z ⊢
  split at z
  · contradiction
  next f =>
    rw [if_neg (fun e => f (Bool.not_inj e))]
    exact congrArg (fun u => some (!u)) (Option.some.inj z)

theorem unchanged :
    Hold.state p (Hold.window p Y) (K-2)=R K := by
  have d : K-2+2=K := by have := bounded_rank p I;omega
  have h := earlier p w (C:=Y) (j:=K-2) (by rw [d];exact prior p w n c)
  rwa [d] at h

theorem altered (valid : c=.head ∨ c=.late) (l : w.length≤n) :
    Hold.step p (Hold.state p (Hold.window p Y) (K-2)) (Hold.window p Y (K-2))=
      take p (R K) (some (!F B)) := by
  have d : K-2+2=K := by have := bounded_rank p I;omega
  rw [unchanged,Hold.bridge p _ _ (by rw [d];apply always;have := bounded_rank p I;omega),
    d,step,inverted p w n c valid l]

theorem head (l : w.length≤n) :
    let k := D (3*n+1)
    let C := changed p w n .head
    (Hold.state p (Hold.window p C) (k-2+1)).pending=some (!(M n (A n)).1) := by
  dsimp only
  have f := altered p w n .head (Or.inl rfl) l
  simp only [index] at f
  rw [Hold.state,f]
  simp only [index,(stage p w n).2.1]
  rfl

theorem low (l : w.length<n) :
    let k := D (3*n+2)
    let C := changed p w n .late
    Hold.result p (Hold.window p C) (k-2)=some (Sparse.swap (tape p w n).head?) := by
  dsimp only
  have f := altered p w n .late (Or.inr rfl) (Nat.le_of_lt l)
  simp only [index] at f
  rw [Hold.result,f]
  simp only [index,(stage p w n).2.2]
  change some (finish p (T n) ((M n (A n)).1,!(M n (A n)).2)).1=_
  have e := Double.generated_pair w (Double.available p) (Nat.le_of_lt l)
  dsimp only at e
  rw [←e]
  simp only [finish,(unpack p w n).1,(unpack p w n).2,
    Double.after_input w (Double.available p) l,Double.step,Double.finish]
  generalize Double.measure p simple F n _=v
  cases v with
  | mk x y => cases x <;> cases y <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
