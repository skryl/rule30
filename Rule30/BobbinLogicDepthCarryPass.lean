import Rule30.BobbinLogicDepthCarryEpoch

/-! Compare a later scan with the old marker using only survival and the side of the first fall. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

/-- The western pair is still live. On the last tick check only its
eastern bit if the old marker occupied that side of the pair. -/
def Pass (s t q : Nat) :=
  (∀ v : Nat,v<t → Launch.high q v=true) ∧
    (if Launch.tap s t (-25) then Launch.high q t else Launch.tap q t (-25))=true

theorem longer {s t q u : Nat} (g : Event s t) (h : Event q u) :
    Pass s t q ↔ Launch.distance s t < Launch.distance q u := by
  have l := (Launch.nearest g).1
  unfold Launch.distance at l ⊢
  by_cases w : u<t
  · have v : ¬ Pass s t q := by
      intro b
      have a := b.1 u w
      rw [h.low] at a;contradiction
    exact iff_of_false v (by split <;> split <;> omega)
  have a : ∀ v : Nat,v<t → Launch.high q v=true :=
    fun v r => h.before v (by omega)
  rw [Pass,and_iff_right a]
  by_cases b : t<u
  · have c := h.before t b
    have d := (Bool.and_eq_true _ _ |>.mp c).2
    rw [c,d]
    cases Launch.tap s t (-25) <;> cases Launch.tap q u (-25) <;> simp <;> omega
  have e : u=t := by omega
  subst u
  rw [h.low]
  cases Launch.tap s t (-25) <;> cases Launch.tap q t (-25) <;> simp <;> omega

def Cross (s t q : Nat) := s<q ∧ Light q ∧ Pass s t q

theorem crossIff {s t : Nat} (g : Event s t) (q : Nat) :
    Cross s t q ↔ s < q ∧ Beyond s t q := by
  constructor
  · rintro ⟨l,h,f⟩
    obtain ⟨u,a⟩ := Launch.finish (Nat.lt_trans g.start l) ((detect q).mp h)
    exact ⟨l,u,(Launch.event q u).mpr a,(longer g a).mp f⟩
  rintro ⟨l,u,h,b⟩
  exact ⟨l,h.2.1,(longer g ((Launch.event q u).mp h)).mpr b⟩

def Notice (s t q : Nat) :=
  Cross s t q ∧ ∀ v,Cross s t v → q ≤ v

theorem noticeIff (k n q : Nat) :
    Notice (beginAt k n) (Launch.duration k) q ↔ q = resetTick k n := by
  have a := nextDeeper k n
  have h := crossIff (Launch.first k n)
  have v : Cross (beginAt k n) (Launch.duration k) (resetTick k n) :=
    (h _).mpr ⟨by unfold resetTick;have := positive k;omega,a.1⟩
  have m : ∀w,Cross (beginAt k n) (Launch.duration k) w → resetTick k n ≤ w :=
    fun w b => (h w).mp b |>.elim (a.2 w)
  exact ⟨fun b => Nat.le_antisymm (b.2 _ v) (m _ b.1),fun e => e.symm ▸ ⟨v,m⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
