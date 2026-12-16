import Rule30.DoubleRelayBobbinTrackLatchMass
import Rule30.DoubleRelayBobbinTrackLatchTiming

/-! A high command starts a gap of residue determined by its phase.
Every intervening low adds a fixed residue. No low pulse has to be
sent to the interval reader. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word cursor line)
open Rotor.Front.Pair.Compass hiding gap
open ForwardLoom.Spur
open TrackClock (gap)
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j : Nat}

def tone (p d : Nat) := (4*(1+weight p)+12*(d-1))%7

def raw (P v : Word) := Walker.signal (table P) (Weave.input v).length
  ((Queue.code (table P)).row (Weave.input v))

theorem raw_cell (P v : Word) (i : Nat) :
    raw P v i=run ((Queue.code (table P)).row (Weave.input v)) (Clock.trace P v false i)
      (Walker.site (table P) (Weave.input v).length
        ((Queue.code (table P)).row (Weave.input v)) i) := rfl

theorem head (P v : Word) (i : Nat) :
    heads (table P) (Weave.input v) i=true ↔ High (initial P v) i := by
  change _ ↔ (line (table P) (Weave.input v) i).head?=some true
  rw [heads]
  cases line (table P) (Weave.input v) i with
  | nil => simp
  | cons b u => simp

theorem true_raw (h : Emitter P v H) (i : Nat) :
    raw P v i=true ↔ High (initial P v) i := by
  rw [raw,Walker.true_bit (table P) (Weave.input v) i (h.ongoing i),head]

theorem head_phase (p : CTS.Program) (i : Nat) :
    Queue.phase p (3*i)=cursor p i := by
  apply Fin.ext
  change 3*i/3%p.size=i%p.size
  rw [show 3*i/3=i by omega]

theorem low (p : CTS.Program) (i e : Nat) :
    TrackClock.wait p i e false%7=3 := by
  have := TrackClock.eight i
  rw [TrackClock.wait,TrackClock.headSkip,Queue.production,if_neg (by decide),Queue.body,Nat.mul_zero]
  omega

theorem tick (t : Tuned P) (h : Emitter P v H) (launch : Bool) (i : Nat) :
    (High (initial P v) i → gap (Clock.trace P v launch) i%7=(4*(1+weight (i%8)))%7) ∧
    (¬High (initial P v) i → gap (Clock.trace P v launch) i%7=12%7) := by
  have z : gap (Clock.trace P v launch) i%7=
      gap (TrackClock.strobes (table P) (Weave.input v)) i%7 := by
    cases launch
    · rfl
    exact (TrackClock.sameGap _ _ _).symm
  rw [z,TrackClock.launchGap (p:=table P) (w:=Weave.input v) (h.ongoing i),Nat.mul_mod,scale]
  constructor
  · intro u
    rw [(head P v i).mpr u,TrackClock.modHigh,head_phase,Nat.add_mod,mass t]
    omega
  intro u
  have b := (not_congr (head P v i)).mpr u
  rw [Bool.eq_false_iff.mpr b,low]

private theorem sum (f : Nat → Nat) (r : ∀k,f k<f (k+1)) (i n a : Nat)
    (u : gap f i%7=a%7)
    (b : ∀k,i<k → k<i+(n+1) → gap f k%7=12%7) :
    (f (i+(n+1))-f i)%7=(a+12*n)%7 := by
  induction n with
  | zero => simpa [gap] using u
  | succ n ih =>
    specialize ih (fun k l e => b k l (by omega))
    specialize b (i+(n+1)) (by omega) (by omega)
    have e : f i≤f (i+(n+1)) := by
      clear ih b
      induction n with
      | zero => exact Nat.le_of_lt (r _)
      | succ n ih => exact Nat.le_trans ih (Nat.le_of_lt (r _))
    rw [gap] at b
    rw [←Nat.add_assoc i (n+1)]
    have := r (i+(n+1))
    omega

theorem value (t : Tuned P) (h : Emitter P v H) (launch : Bool)
    (a : Adj (initial P v) i j) :
    (Clock.trace P v launch j-Clock.trace P v launch i)%7=tone (i%8) (j-i) := by
  obtain ⟨u,_,l,b⟩ := a
  obtain ⟨n,rfl⟩ : ∃n,j=i+(n+1) := ⟨j-i-1,by omega⟩
  unfold tone
  rw [show i+(n+1)-i-1=n by omega]
  exact sum _ (Clock.rising P v launch) i n _ ((tick t h launch i).1 u)
    (fun k e f => (tick t h launch k).2 (b k e f))

theorem legal (h : Emitter P v H) (a : Adj (initial P v) i j) :
    valid (i%8) (j-i) := by
  have z : v≠[] := fun e => h.ongoing 0 ((Weave.empty v).mpr e)
  rw [←Clock.phase h i]
  exact jumps P (false,v) z a

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
