import Rule30.QueueDialFlintPort

/-! The observer now uses only the ray one cell west of the sender, both to advance the gauges and to read the report. The public clock, gauge widths and phase pulse remain external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

variable (p : CTS.Program) (w : Word) (n : Nat)

def channel := port (seed p w)
def arrivedAt := path exactTime p (channel p w) (pad p w) (scale w) w n
def opened (k t : Nat) :=
  ∃u h r,arrivedAt p w n u h r ∧ h≠r ∧
    (∀j<k,∀e,sample exactTime (channel p w) n u h j e=false) ∧ t=Glide.next u k+h*6

theorem timely (k : Nat) :
    Glide.next (pulse p w n) k+front w n*6+23<Glide.next (pulse p w n) (k+1) := by
  have z := room p w n k
  omega

variable (g : mask w=false)
include g
theorem exactRead (b : Bool) (v : Word) (y : flow p w n=b::v) (j : Nat)
    (l : j≤count w n) (e : Bool) :
    sample exactTime (channel p w) n (pulse p w n) (front w n) j e=
      (decide (j=count w n) && (b==e)) := by
  have f := enough w n
  have r : first w n+j≤target w n := by unfold count at l;omega
  have h := read p w n (first w n+j) e b v g y (Nat.le_add_right _ j) r
  have z : (first w n+j=target w n)=(j=count w n) := by apply propext;unfold count;omega
  unfold sample listen
  rw [along,channel,show exactTime.value n j e=0 from rfl,Nat.add_zero]
  unfold atTime at h
  simp only [h,activeAt,z]

theorem pick (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    choice exactTime (channel p w) n (pulse p w n) (front w n) k c ↔ k=count w n ∧ c=b := by
  have f (i : Nat) (l : i<count w n) (e : Bool) :
      sample exactTime (channel p w) n (pulse p w n) (front w n) i e=false := by
    rw [exactRead p w n g b v y _ (Nat.le_of_lt l) e,decide_eq_false (Nat.ne_of_lt l),Bool.false_and]
  have m (e : Bool) :
      sample exactTime (channel p w) n (pulse p w n) (front w n) (count w n) e=(b==e) := by
    rw [exactRead p w n g b v y _ (Nat.le_refl _) e,decide_eq_true rfl,Bool.true_and]
  constructor
  · rintro ⟨h,j⟩
    rcases Nat.lt_trichotomy k (count w n) with r|r|r
    · rw [f _ r c] at j;exact False.elim (Bool.false_ne_true j)
    · rw [r,m,beq_iff_eq] at j;exact ⟨r,j.symm⟩
    have z := h _ r b
    rw [m,beq_self_eq_true] at z
    exact False.elim (Bool.false_ne_true z.symm)
  rintro ⟨rfl,rfl⟩;exact ⟨f,by rw [m,beq_self_eq_true]⟩

theorem advanceOne (live : flow p w n≠[]) (t h r : Nat) :
    move exactTime (channel p w) n (pulse p w n) (front w n) (rear p w n)
      (p.rules (Cursor.slot p n)) t h r ↔
    t=pulse p w (n+1) ∧ h=front w (n+1) ∧ r=rear p w (n+1) := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  rw [←advanced p w n g live exactTime]
  simp only [move,pick p w n g b v y,picked p w n b v g y]

theorem track (t h r : Nat) (ready : ∀i<n,flow p w i≠[]) :
    arrivedAt p w n t h r ↔ t=pulse p w n ∧ h=front w n ∧ r=rear p w n := by
  unfold arrivedAt
  induction n generalizing t h r with
  | zero => rw [path,setup p w g]
  | succ n ih =>
    have old := fun i (l : i<n) => ready i (by omega)
    rw [path,←advanceOne p w n g (ready n (by omega))]
    constructor
    · rintro ⟨u,i,k,q,f⟩
      obtain ⟨u',i',k'⟩ := (ih _ _ _ old).mp q
      rwa [u',i',k'] at f
    exact fun f => ⟨_,_,_,(ih _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f⟩

theorem windowAt (live : flow p w n≠[]) (k t : Nat) :
    opened p w n k t ↔ k≤count w n ∧ t=start p w n k := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases q : flow p w n with
    | nil => exact False.elim (live q)
    | cons b v => exact ⟨b,v,rfl⟩
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have f : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  constructor
  · rintro ⟨u,h,r,e,_,q,z⟩
    obtain ⟨u',h',_⟩ := (track p w _ g _ _ _ old).mp e
    rw [u',h'] at q z
    refine ⟨Nat.le_of_not_gt ?_,z⟩
    intro l
    have v' := q _ l b
    rw [exactRead p w n g b v y _ (Nat.le_refl _),decide_eq_true rfl,Bool.true_and,beq_self_eq_true] at v'
    exact Bool.false_ne_true v'.symm
  rintro ⟨l,t'⟩
  refine ⟨_,_,_,(track p w _ g _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f,?_,t'⟩
  intro j e c
  have h : j<count w n := by omega
  rw [exactRead p w n g b v y _ (Nat.le_of_lt h),decide_eq_false (Nat.ne_of_lt h),Bool.false_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
