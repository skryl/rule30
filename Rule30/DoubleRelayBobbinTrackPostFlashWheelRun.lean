import Rule30.DoubleRelayBobbinTrackPostFlashWheel
import Rule30.CompassQueueFlareEdit

/-! Expose each gate as four fixed cells plus a new contact. One
complete autonomous return inverts the input. At any handoff a
single change to the actual contact inverts every later copy. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false

variable {x y : Row} {j : Int} {k : Slot} {q : Bool}

private theorem split (x : Row) (j : Int) :
    word x (j-5) 6=(x (j-5)).toNat+2*word x (j-4) 4+32*(x j).toNat := by
  simp only [word,show j-5+1=j-4 by omega,show j-4+1+1+1+1=j by omega]
  omega

theorem aperture :
    Socket x j k q ↔
      Base x (j-4) k.phase ∧ word x (j-4) 4=k.guard ∧ x j=q := by
  have a : low k=(bit (angle k)).toNat+2*k.guard := by cases k <;> decide
  constructor
  · intro h
    have w : x (j-5)=bit (angle k) := by
      have e := Center.word_bit x (j-5) (show 0<6 by decide)
      rw [h.2,Int.natCast_zero,Int.add_zero] at e
      rw [←e]; cases k <;> cases q <;> decide
    refine ⟨?_,?_,h.bit⟩
    · intro i l
      by_cases r : i<j-5
      · rw [h.1 _ r,show angle k+(i-(j-5))=k.phase+(i-(j-4)) by unfold Slot.phase;omega]
      rw [show i=j-5 by omega,w,show k.phase+(j-5-(j-4))=angle k by unfold Slot.phase;omega]
    have z := h.2
    rw [split,h.bit,w] at z
    omega
  rintro ⟨g,b,d⟩
  constructor
  · intro i l
    rw [g _ (by omega),show k.phase+(i-(j-4))=angle k+(i-(j-5)) by unfold Slot.phase;omega]
  rw [split,g _ (by omega),show k.phase+(j-5-(j-4))=angle k by unfold Slot.phase;omega,b,d,a]

/-- At a fresh contact the entire suffix may be changed. -/
theorem Socket.replace (h : Socket x j k q) (s : ∀i<j,y i=x i) : Socket y j k (y j) := by
  obtain ⟨g,b,_⟩ := aperture.mp h
  apply aperture.mpr
  refine ⟨fun i l => (s i (by omega)).trans (g _ l),?_,rfl⟩
  rw [←b]
  simp only [word]
  rw [s _ (by omega),s _ (by omega),s _ (by omega),s _ (by omega)]

theorem Socket.flip (h : Socket x j k q) : Socket (Copy.flip x j) j k (!q) := by
  have r := h.replace (y:=Copy.flip x j) (by intro i l; rw [Copy.flip,if_neg (by omega)])
  rwa [show Copy.flip x j j=(!q) by rw [Copy.flip,if_pos rfl,h.bit]] at r

theorem Socket.turn (h : Socket x j k q) :
    Socket (run x 26) (j-13) k (!q) := by
  have z := h.advance.advance.advance.advance
  rw [←run_add,←run_add,←run_add] at z
  have t : k.ticks+(k.next.ticks+(k.next.next.ticks+k.next.next.next.ticks))=26 :=
    by cases k <;> rfl
  have a : j-k.west-k.next.west-k.next.next.west-k.next.next.next.west=j-13 :=
    by cases k <;> simp only [Slot.next,Slot.west] <;> omega
  have b : k.next.next.next.next=k := by cases k <;> rfl
  have d : k.next.next.next.payload (k.next.next.payload (k.next.payload (k.payload q)))=(!q) :=
    by cases k <;> cases q <;> rfl
  rwa [t,a,b,d] at z

def charge (q : Bool) (m : Nat) := xor q (decide (m%2=1))

theorem Socket.orbit (h : Socket x j k q) (m : Nat) :
    Socket (run x (26*m)) (j-13*↑m) k (charge q m) := by
  induction m with
  | zero => simpa [run,charge]
  | succ m ih =>
    have z := ih.turn
    rw [←run_add] at z
    rw [Nat.mul_succ,show j-13*↑(m+1:Nat)=j-13*↑m-13 by omega,
        show charge q (m+1)=(!charge q m) by
          rcases (show m%2=0 ∨ m%2=1 by omega) with u|u <;>
            cases q <;> simp [charge,Nat.add_mod,u]]
    exact z

theorem Socket.causal (h : Socket x j k q) (m : Nat) :
    run x (26*m) (j-13*↑m)=charge q m ∧
    run (Copy.flip x j) (26*m) (j-13*↑m)=(!charge q m) := by
  have e : charge (!q) m=(!charge q m) := by
    unfold charge
    cases q <;> cases decide (m%2=1) <;> rfl
  exact ⟨(h.orbit m).bit,(h.flip.orbit m).bit.trans e⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Wheel
