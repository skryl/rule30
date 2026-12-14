import Rule30.ForwardBroadcastLocal
import Rule30.ForwardBroadcastWave

/-!
At any receiver compare two launch rows. In the comparison E is
reversed and every other ray is untouched. Arrival and the loaded
triple still agree. The written B and the computed C both reverse.
Changing D instead preserves the entire low operation.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge flipSite)

def station (v : Frame) (i : Nat) := block (context v) i

structure Line (v : Frame) (b : Block) : Prop where
  active : Active b
  base : b.base=(context v).x
  front : b.slot.f=endAt v.e
  aligned : b.period%16=0

def contact (v : Frame) (b : Block) := tune v.e+b.slot.flight
def channel (v : Frame) (b : Block) (e : Bool) :=
  if v.e=e then b.slot.code else other b.slot.code

def readAt (v : Frame) (b : Block) (x : Tape) (t : Nat) :=
  read (steps x (contact v b+t)) b.d

def observeIn (v : Frame) (b : Block) (x : Tape) := cells (steps x (contact v b)) b.d

variable {u v : Frame} {b : Block} {x y : Tape}

theorem locate (v : Frame) (i : Nat) :
    Line v (station v i) ∧ endAt v.e+12802+i≤(station v i).d := by
  obtain ⟨a,c⟩ := located (initial v) i
  have m (n : Nat) (e : 4≤n) : 2^n%16=0 := by
    rw [show n=4+(n-4) by omega,Nat.pow_add]
    exact Nat.mul_mod_right _ _
  refine ⟨⟨a,rfl,((initial v).place i).2.2,?_⟩,c⟩
  unfold station block Block.period Context.place
  dsimp only
  unfold ForwardBalance.choose
  split <;> apply m <;> omega

theorem Line.edge (h : Line v b) : Edge b.base b.slot.f := by
  rw [h.front,h.base]
  exact (initial v).edge

theorem Line.range (h : Line v b) : endAt v.e+12802≤b.d := by
  rw [←h.front]
  exact h.active.circuit.arm.range

theorem Line.distance (h : Line v b) :
    5376≤contact v b ∧ 468+2*contact v b<b.d ∧
    b.d-(468+2*contact v b)=2-b.slot.code.val/16 := by
  obtain ⟨a,c,e,_⟩ := h.active.circuit.arm.arrival
  rw [h.front] at c e
  unfold endAt at c e
  unfold contact Block.d
  omega

theorem Line.phase (h : Line v b) (q : Bool) :
    let p := channel v b q
    p.val/16=b.slot.code.val/16 ∧
    (ForwardBroadcast.phase q+contact v b)%16=p.val%16 := by
  have e := h.active.circuit.arm.arrival.2.2.2
  have := b.slot.code.isLt
  unfold channel contact tune ForwardBroadcast.phase
  cases v.e <;> cases q <;> simp [other] <;> omega

theorem empty (a : Through x (send u) b.d) :
    Blank x 468 (b.d+1) := by
  intro i e k
  exact (a i (by omega)).trans ((send_edge u).after _ e)

theorem Line.cone (h : Line v b) (a : Through x (send u) b.d) :
    Cone (steps x (contact v b)) b.d
      (ForwardCarry.driver (channel v b u.e) true) 4260 := by
  obtain ⟨n,j,k⟩ := h.distance
  obtain ⟨c,g⟩ := h.phase u.e
  have r := (empty a).carry ((send_leads u).copy (a.short (by omega)))
    (contact v b) (by omega)
  rw [after _ _ n,show wave (ForwardBroadcast.phase u.e+contact v b)=
        wave (delay true+(channel v b u.e).val%16) by
      unfold wave
      exact congrArg (flow ForwardReach.origin) (by rw [g];simp [delay])] at r
  have := h.range
  intro i e
  rw [ForwardCarry.driver,Nat.testBit_shiftLeft,c]
  by_cases z : i≥2-b.slot.code.val/16
  · unfold endAt at *
    rw [decide_eq_true z,Bool.true_and,←r.bit _ (by unfold depth;omega) (by omega)]
    congr 1
    omega
  rw [decide_eq_false z,Bool.false_and]
  exact (empty a).time _ _ (by omega) (by omega)

theorem Line.entry (h : Line v b) (a : Through x (send u) b.d)
    (t : Nat) (e : t≤2128) :
    readAt v b x t=entry (channel v b u.e) true (observeIn v b x).index t := by
  have := h.range
  unfold endAt at this
  rw [readAt,steps_add,ForwardBalance.read,(h.cone a).observe (by omega) (by omega) t (by omega)]
  rfl

theorem Line.no_early (h : Line v b) (a : Beyond y x 468) :
    observeIn v b y=observeIn v b x := by
  have := h.distance
  rw [observeIn,observeIn,cells,cells,a.time _ (b.d+1) (by omega),
    a.time _ (b.d+2) (by omega),a.time _ (b.d+3) (by omega),a.time _ (b.d+4) (by omega)]

theorem Line.changed (h : Line v b) (a : Through x (send v) b.d) :
    let p := planFor b
    let f := readAt v b x
    let g := readAt v b (flipSite x 68)
    g p.load=f p.load ∧ g p.write=(f p.write).reprogram ∧
      (g p.result).c=(!(f p.result).c) := by
  have t : Through (flipSite x 68) (send (change v)) b.d := by
    rw [←send_change]
    intro i e
    simp only [flipSite,a i e]
  have s : Beyond (flipSite x 68) x 468 := by
    intro i e
    rw [flipSite,if_neg (by omega)]
  have := bounds b
  have r := (writes b.slot.code (b.slot.mode b.base)).2.2.2.2 (observeIn v b x).index
  dsimp only
  rw [h.entry t _ (by omega),h.entry t _ (by omega),h.entry t _ (by omega),
    h.no_early s,h.entry a _ (by omega),h.entry a _ (by omega),h.entry a _ (by omega)]
  have c : channel v b (change v).e=other b.slot.code := by
    simp [channel,change]
  rw [c,show channel v b v.e=b.slot.code by simp [channel]]
  exact ⟨r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩

theorem Line.kept (h : Line v b) (a : Through x (send v) b.d)
    (t : Nat) (e : t≤2128) :
    readAt v b (flipSite x 67) t=readAt v b x t := by
  have r : Through (flipSite x 67) (send (keep v)) b.d := by
    rw [←send_keep]
    intro i l
    simp only [flipSite,a i l]
  have s : Beyond (flipSite x 67) x 468 := by
    intro i l
    rw [flipSite,if_neg (by omega)]
  rw [h.entry r _ e,h.no_early s,h.entry a _ e]
  rfl

end Rule30.ForwardBroadcast
