import Rule30.QueueDialDawnPlate

/-! An entire 68-tick interval, placed anywhere inside a high late window, contains exactly one instance of the same literal pattern. -/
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

def residue (w : Word) (n : Nat) := stampAt (phase (-↑(target w n)))
def nextHit (u r : Nat) := (r+68-u%68)%68

theorem modular (u r : Nat) (hr : r<68) :
    nextHit u r<68 ∧ ∀i<68,(u+i)%68=r ↔ i=nextHit u r := by
  unfold nextHit;constructor
  · omega
  intro i h;omega

variable (a : Shift) (p : CTS.Program) (w : Word) (n : Nat)
def seen := ∃t,enabled a p w n t ∧ glyph (seed p w) t=true
def once (c : Nat) :=
  ∃k s,openAt a p w n k s ∧
    ∃i<68,∀j<68,glyph (seed p w) (s+(c+j))=true ↔ j=i

variable (g : mask w=false) (live : flow p w n≠[])
include g live

theorem exactly (k s : Nat) (e : openAt a p w n k s) (u : Nat) (hu : u≤n+28) :
    glyph (seed p w) (s+u)=true ↔
      k=count w n ∧ (flow p w n).head?=some true ∧ u%68=residue w n := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases h : flow p w n with
    | nil => exact False.elim (live h)
    | cons b v => exact ⟨b,v,rfl⟩
  obtain ⟨f,q⟩ := (attempts a p w n g live _ _).mp e
  rw [q,start,along,y,List.head?_cons,Option.some.injEq]
  have l : first w n+k≤target w n := by have := enough w n;unfold count at f;omega
  have h := stamp p w n _ b v g y (Nat.le_add_right _ k) l _ hu true
  rw [show lapsAt true=6 from rfl] at h
  rw [h,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,beq_iff_eq]
  have z : first w n+k=target w n ↔ k=count w n := by unfold count;omega
  rw [z,and_assoc]
  apply and_congr_right
  intro r
  rw [r,count,Nat.add_sub_of_le (enough w n),residue]

theorem interval (c : Nat) (fit : c+67≤n+28) :
    once a p w n c ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨k,s,e,i,h,t⟩
    exact ((exactly a p w n g live _ _ e (c+i) (by omega)).mp ((t i h).mpr rfl)).2.1
  intro y
  have e := (attempts a p w n g live (count w n) _).mpr ⟨Nat.le_refl _,rfl⟩
  have r : residue w n<68 := Nat.lt_of_le_of_lt (exactTimeRange _).2 (by decide)
  obtain ⟨l,z⟩ := modular c _ r
  refine ⟨_,_,e,_,l,?_⟩
  intro j u
  rw [exactly a p w n g live _ _ e _ (by omega),z j u]
  simp only [y,eq_self_iff_true,true_and]

theorem correct (fit : 19≤n) :
    seen a p w n ↔ (flow p w n).head?=some true := by
  constructor
  · rintro ⟨_,⟨k,s,u,e,l,rfl⟩,h⟩
    exact ((exactly a p w n g live _ _ e _ l).mp h).2.1
  intro y
  have e := (attempts a p w n g live (count w n) _).mpr ⟨Nat.le_refl _,rfl⟩
  have r : residue w n≤47 := (exactTimeRange _).2
  have f : residue w n≤n+28 := by omega
  exact ⟨_,⟨_,_,_,e,f,rfl⟩,(exactly a p w n g live _ _ e _ f).mpr
    ⟨rfl,y,Nat.mod_eq_of_lt (by omega)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
