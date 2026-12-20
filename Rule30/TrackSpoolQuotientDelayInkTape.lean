import Rule30.TrackSpoolQuotientDelayInkSlots

/-!
A fixed two-head unit plus one independent weight for each suffix
bit. The constant charge of 28 places the empty write sites in
phase. No weight depends on any bit of the queue.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def slots (i : Nat) : Word → Code
  | [] => []
  | c::w => (2*standard.weight i,!c)::slots (i+1) w

def weights (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (2*standard.weight i)::weights (i+1) n

def data (a b : Bool) (w : Word) : Code := (28,false)::(1,!a)::(20,!b)::slots 1 w
def source (a b : Bool) (w : Word) := board (data a b w) (meter w.length)
def date (a b : Bool) (w : Word) := time (data a b w) (meter w.length)
def pulse (a b : Bool) (w : Word) := frame (source a b w) (date a b w)

theorem slotsOK (i : Nat) (w : Word) :
    (slots i w).map Prod.fst=weights i w.length ∧
    (slots i w).map Prod.snd=w.map Bool.not ∧
    Pace.Halve.value (slots i w)=2*standard.pack i w := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨g,h,f⟩ := ih (i+1)
    have t := fit (slots (i+1) w)
    unfold Pace.Halve.value at f ⊢
    rw [slots,List.map_cons,List.map_cons,List.map_cons,List.length_cons,weights,g,h,bound,
      sum,Layout.pack,Layout.part]
    cases b <;> simp <;> omega

variable (a b : Bool) (w : Word)

theorem fixed :
    (data a b w).map Prod.fst=28::1::20::weights 1 w.length ∧
    (data a b w).map Prod.snd=false::(a::b::w).map Bool.not := by
  obtain ⟨u,z,_⟩ := slotsOK 1 w
  simp [data,u,z]

theorem charged : Charged (data a b w) a b w := by
  have k := (slotsOK 1 w).2.2
  have h := fit (slots 1 w)
  unfold Pace.Halve.value at k
  unfold Charged Pace.Halve.value data delay
  cases a <;> cases b <;> simp [bound,sum] <;> omega

theorem dimensions (c d : Bool) (r : Word) (e : w.length=r.length) :
    let v := align (data a b w) (meter w.length)
    let u := align (data c d r) (meter r.length)
    Pace.age v=Pace.age u ∧ Pace.top 164 v=Pace.top 164 u := by
  have t : (data a b w).map Prod.fst=(data c d r).map Prod.fst := by
    rw [(fixed _ _ _).1,(fixed _ _ _).1,e]
  dsimp only
  apply same
  rw [align,align,List.map_append,List.map_append,t,(same t).1,e]

theorem earliest :
    mark (pulse a b w) 0 ∧ ∀t<date a b w,¬mark (frame (source a b w) t) 0 :=
  Spread.first _ _

theorem finite :
    ∃r,(∀i,i< -1 → source a b w i=false) ∧ ∀i,r≤i → source a b w i=false :=
  ⟨_,tails _ _⟩

theorem entered :
    Strip (pulse a b w) (-10) 37 (header a b) ∧
    Keeps (pulse a b w) w ∧ Guard (pulse a b w) w :=
  ⟨current (charged a b w),carry (charged a b w),protect (charged a b w)⟩

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
