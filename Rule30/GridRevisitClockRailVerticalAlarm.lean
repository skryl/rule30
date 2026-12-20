import Rule30.GridRevisitClockRailVerticalCode

/-! A vertical local test on one fixed column, independent of clock
phase. Every idle column stays quiet. A first deviation after 163 or
more correct readings activates the test precisely at that deviation. -/
namespace Rule30.Grid.Revisit.ClockRail.Vertical
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000
set_option maxRecDepth 40000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}

def offset (j : Int) : Nat := ((1425*j)%10695).toNat

theorem column (t : Nat) (j : Int) : Rule30.run blank t j=wave (offset j+t) := by
  rw [blank_run,idle,wave,←phase,←phase (offset j+t),
      show (offset j+t)%15=t%15 by unfold offset;omega,
      show ((↑t-j:Int)%713).toNat%713=(offset j+t)%713 by unfold offset;omega]

abbrev Sample := Fin 164 → Bool
def read (y : Row) (j : Int) (t : Nat) : Sample :=
  fun i => Rule30.run y (t+i.val) j

def broken (v : Sample) : Prop :=
  ¬∃r : Fin 10695, ∀i : Fin 164,v i=wave (r.val+i.val)

def alarm (y : Row) (j : Int) (t : Nat) :=
  163≤t ∧ broken (read y j (t-163))

theorem allowed {v : Sample} (r : Nat) (h : ∀i : Fin 164,v i=wave (r+i.val)) :
    ¬broken v := by
  intro e
  refine e ⟨⟨r%10695,by omega⟩,fun i => ?_⟩
  rw [h,raw,raw];congr 1;dsimp;omega

theorem idle_alarm (j : Int) (t : Nat) : ¬alarm blank j t := by
  rintro ⟨_,h⟩
  exact allowed (offset j+(t-163)) (fun i => by
    rw [read,column,Nat.add_assoc]) h

theorem recognize {v : Sample} (r : Nat) (h : ∀i : Fin 164,i.val<163 → v i=wave (r+i.val))
    (e : v 163≠wave (r+163)) : broken v := by
  rintro ⟨z,g⟩
  have q : ∀i<163,wave (r+i)=wave (z.val+i) :=
    fun i l => (h ⟨i,by omega⟩ l).symm.trans (g ⟨i,by omega⟩)
  have a := unique q
  apply e
  rw [g,raw,raw,show (163:Fin 164).val=163 by rfl,
    show (z.val+163)%10695=(r+163)%10695 by omega]

theorem deviation (p : Nat) (j : Int) (h : 163≤t)
    (a : ∀u<t,Rule30.run y u j=wave (p+u)) (e : Rule30.run y t j≠wave (p+t)) :
    alarm y j t ∧ ∀u<t,¬alarm y j u := by
  constructor
  · refine ⟨h,recognize (p+(t-163)) ?_ ?_⟩
    · intro i l;rw [read,a _ (by omega),Nat.add_assoc]
    · rw [read,show (163:Fin 164).val=163 by rfl,Nat.add_assoc,Nat.sub_add_cancel h]
      exact e
  intro u l z
  have g := z.1
  exact allowed (p+(u-163)) (fun i => by
    rw [read,a _ (by omega),Nat.add_assoc]) z.2

theorem shift (j : Int) (u : Nat) (h : alarm (Rule30.run y d) j u) :
    alarm y j (d+u) := by
  have e : read y j (d+u-163)=read (Rule30.run y d) j (u-163) := by
    funext i
    have := h.1
    rw [read,read,show d+u-163+i.val=d+(u-163+i.val) by omega,run_add]
  exact ⟨by have := h.1;omega,by rw [e];exact h.2⟩

end Rule30.Grid.Revisit.ClockRail.Vertical
