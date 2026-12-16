import Rule30.QueueDialDawnPath

/-! Enable the whole late interval at every attempted ray. The enable rule only asks whether the preceding attempts were quiet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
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

variable (a : Shift) (p : CTS.Program) (w : Word) (n : Nat)

def openAt (k t : Nat) :=
  ∃u h r,reached a p w n u h r ∧ h≠r ∧
    (∀j<k,∀e,sample a (trace p w) n u h j e=false) ∧ t=Glide.next u k+h*6

def enabled (t : Nat) :=
  ∃k s u,openAt a p w n k s ∧ u≤n+28 ∧ t=s+u
def high := ∃t,enabled a p w n t ∧ trace p w t=true
def full := ∃k s,openAt a p w n k s ∧ ∀u≤n+28,trace p w (s+u)=true

def start (k : Nat) := Glide.next (pulse p w n) k+front w n*6
variable (g : mask w=false) (live : flow p w n≠[])
include g live

theorem attempts (k t : Nat) :
    openAt a p w n k t ↔ k≤count w n ∧ t=start p w n k := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases q : flow p w n with
    | nil => exact False.elim (live q)
    | cons b v => exact ⟨b,v,rfl⟩
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have f : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  constructor
  · rintro ⟨u,h,r,e,_,q,z⟩
    obtain ⟨u',h',_⟩ := (route a p w _ g _ _ _ old).mp e
    rw [u',h'] at q z
    refine ⟨Nat.le_of_not_gt ?_,z⟩
    intro l
    have v' := q _ l b
    rw [sample,active p w n b v g y b _ (a.bound ..),beq_self_eq_true] at v'
    exact Bool.false_ne_true v'.symm
  rintro ⟨l,t'⟩
  exact ⟨_,_,_,(route a p w _ g _ _ _ old).mpr ⟨rfl,rfl,rfl⟩,f,
    fun j e c => quiet p w n b v g y _ (Nat.lt_of_lt_of_le e l) c _ (a.bound ..),t'⟩

theorem enabledBit (k s : Nat) (e : openAt a p w n k s) (u : Nat) (l : u≤n+28) :
    trace p w (s+u)=true ↔ k=count w n ∧ (flow p w n).head?=some true := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases q : flow p w n with
    | nil => exact False.elim (live q)
    | cons b v => exact ⟨b,v,rfl⟩
  obtain ⟨f,s'⟩ := (attempts a p w n g live _ _).mp e
  rw [s',y,List.head?_cons,Option.some.injEq]
  change listen (trace p w) (Glide.next (pulse p w n) k) (front w n) true u=true ↔ _
  rcases Nat.lt_or_eq_of_le f with h|h
  · rw [quiet p w n b v g y _ h true u l]
    simp [Nat.ne_of_lt h]
  rw [h,active p w n b v g y true u l,beq_iff_eq]
  simp

theorem detected : high a p w n ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨_,⟨k,s,u,e,l,rfl⟩,t⟩
    exact ((enabledBit a p w n g live k s e u l).mp t).2
  intro y
  have f := (attempts a p w n g live (count w n) _).mpr ⟨Nat.le_refl _,rfl⟩
  exact ⟨_,⟨_,_,0,f,Nat.zero_le _,rfl⟩,(enabledBit a p w n g live _ _ f 0 (Nat.zero_le _)).mpr ⟨rfl,y⟩⟩

theorem sustained : full a p w n ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨k,s,e,t⟩
    exact ((enabledBit a p w n g live k s e 0 (Nat.zero_le _)).mp (t 0 (Nat.zero_le _))).2
  intro y
  have f := (attempts a p w n g live (count w n) _).mpr ⟨Nat.le_refl _,rfl⟩
  exact ⟨_,_,f,fun u l => (enabledBit a p w n g live _ _ f u l).mpr ⟨rfl,y⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
