import Rule30.DoubleRelayBobbinTrackPostFlashWheelRun

/-! Three guard cells suffice for two arbitrary adjacent operands.
Their Rule 30 NOR becomes the recurring datum. A one-tick prelude
feeds the same gate from two bits separated by one arbitrary contact, obtaining AND when it is low. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel.Logic
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false
variable {x y : Row} {i : Int} {a b : Bool}

def Pair (x : Row) (i : Int) :=
  Base x (i-3) 131 ∧ x (i-3)=false ∧ x (i-2)=true ∧ x (i-1)=true

/-- Either input and the entire eastern tail are free. -/
theorem Pair.nor (h : Pair x i) :
    Socket (Rule30.step x) i .b (!(x i || x (i+1))) := by
  let y : Row := fun j => if j=i then false else x j
  have p : Socket y (i+1) .a (x (i+1)) := by
    apply aperture.mpr
    rw [show i+1-4=i-3 by omega]
    refine ⟨fun j l => ?_,?_,?_⟩
    · rw [show y j=x j by simp [y,show j≠i by omega]]
      exact h.1 j l
    · simp only [word,show i-3+1=i-2 by omega,show i-2+1=i-1 by omega,
        Int.sub_add_cancel]
      simp [y,h.2.1,h.2.2.1,h.2.2.2,show i-3≠i by omega,show i-2≠i by omega,
        show i-1≠i by omega]
      rfl
    simp [y,show i+1≠i by omega]
  have s := p.advance
  rw [show Slot.a.west=1 from rfl,Int.add_sub_cancel] at s
  have t := s.replace (y:=Rule30.step x) (by
    intro j l
    change Rule30.step x j=Rule30.step y j
    rw [Rule30.step,Rule30.step]
    by_cases e : j=i-1
    · rw [e,localRule,localRule]
      simp [y,h.2.2.2,show i-1-1≠i by omega,show i-1≠i by omega]
    simp [y,show j-1≠i by omega,show j≠i by omega,show j+1≠i by omega])
  have v : Rule30.step x i=(!(x i || x (i+1))) := by
    rw [Rule30.step,h.2.2.2,localRule,Bool.true_xor]
  rwa [v] at t

theorem Pair.refresh (h : Pair x i) (g : ∀j<i,y j=x j) : Pair y i :=
  ⟨fun j l => (g j (by omega)).trans (h.1 _ l),
   (g _ (by omega)).trans h.2.1,(g _ (by omega)).trans h.2.2.1,
   (g _ (by omega)).trans h.2.2.2⟩

def Pins (x : Row) (i : Int) (a c b : Bool) :=
  Base x (i-2) 93 ∧ x (i-2)=false ∧ x (i-1)=true ∧ x i=a ∧ x (i+1)=c ∧ x (i+2)=b

variable {c : Bool}

theorem Pins.prelude (h : Pins x i a c b) :
    Pair (Rule30.step x) i ∧ Rule30.step x i=(!(a || c)) ∧ Rule30.step x (i+1)=xor a (c || b) := by
  rcases h with ⟨g,z,w,p,u,q⟩
  have f : x (i-3)=false := by
    rw [g _ (by omega),show 93+(i-3-(i-2))=92 by omega]
    decide
  have r : x (i-4)=false := by
    rw [g _ (by omega),show 93+(i-4-(i-2))=91 by omega]
    decide
  have v := g.next (d:=true) (.inl rfl)
  rw [show back true=1 from rfl,show i-2-1=i-3 by omega] at v
  refine ⟨⟨v,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [Rule30.step,localRule,show i-3-1=i-4 by omega,show i-3+1=i-2 by omega,
      show i-2-1=i-3 by omega,show i-2+1=i-1 by omega,show i-1-1=i-2 by omega,
      Int.sub_add_cancel,Int.add_sub_cancel,show i+1+1=i+2 by omega,f,r,z,w,p,u,q] <;>
    simp

theorem Pins.gate (h : Pins x i a c b) :
    Socket (run x 2) i .b (a && (c || b)) := by
  obtain ⟨g,p,q⟩ := h.prelude
  have r := g.nor
  rw [p,q,show (!(!(a || c) || xor a (c || b)))=(a && (c || b)) by
    cases a <;> cases c <;> cases b <;> rfl] at r
  exact r

def Ready (x : Row) (i : Int) (a b : Bool) := Pins x i a false b

theorem Ready.and (h : Ready x i a b) : Socket (run x 2) i .b (a && b) := by
  simpa only [Bool.false_or] using Pins.gate h

theorem Ready.repeat (h : Ready x i a b) (n : Nat) :
    run x (2+26*n) (i-13*↑n)=charge (a && b) n := by
  rw [run_add]
  exact (h.and.orbit n).bit

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel.Logic
