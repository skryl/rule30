import Rule30.DoubleRelayBobbinTrackPulseCountField

/-! A finite check of all input pairs and both independent choices of
keeping, clearing or setting each of the two generated pins. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock)
set_option Elab.async false
set_option maxHeartbeats 3000000

def payload (e : Edit) (q : Pair) : Pair := (e.1.getD q.1,e.2.getD q.2)
def verdict (e : Edit) (q : Pair) := (payload e q).1 && (payload e q).2
def high (q : Pair) (e : Edit) (u : Nat) := !(decide (u=95) && verdict e q)

abbrev aperture (q : Pair) (e : Edit) (u : Nat) :=
  (coil q e u).testBit 0=false ∧ (coil q e u).testBit 1=high q e u

def facts (q : Pair) (e : Edit) :=
  (advanceAt q 45 (coil q e 45)).testBit 2=q.1 ∧
  (advanceAt q 74 (coil q e 74)).testBit 3=q.2 ∧
  (coil q e 46).testBit 2=(payload e q).1 ∧
  (coil q e 75).testBit 3=(payload e q).2 ∧
  (coil q e 47).testBit 1=(payload e q).1 ∧
  (verdict e q=true → (coil q e 79).testBit 1=false)

def valid (q : Pair) (e : Edit) :=
  aperture q e 0 ∧ aperture q e 8 ∧
  aperture q e (left q) ∧ aperture q e (left q+8) ∧
  aperture q e 44 ∧ aperture q e 52 ∧
  aperture q e (right q) ∧ aperture q e (right q+8) ∧
  aperture q e 87 ∧ aperture q e 95

private def choice (i : Fin 3) : Option Bool := if i.val=2 then none else some (decide (i.val=1))

private theorem full (b : Option Bool) : ∃i : Fin 3,b=choice i := by
  rcases b with _|(_|_)
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem chart (q : Pair) (e : Edit) : valid q e ∧ facts q e := by
  rcases q with ⟨a,b⟩
  rcases e with ⟨c,d⟩
  obtain ⟨i,rfl⟩ := full c
  obtain ⟨j,rfl⟩ := full d
  exact (show ∀r s : Bool,∀m n : Fin 3,valid (r,s) (choice m,choice n) ∧
    facts (r,s) (choice m,choice n) by unfold valid facts; decide +kernel) a b i j

def pulse (q : Pair) (u : Nat) := port q u ∨ ∃r,port q r ∧ u=r+8

theorem smallPulse {q : Pair} {u : Nat} (h : pulse q u) : u≤95 := by
  rcases h with h|⟨r,h,rfl⟩ <;> have := small h <;> omega

theorem testAt {q : Pair} {u : Nat} (h : pulse q u) (e : Edit) : aperture q e u := by
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉,t₁₀⟩ := (chart q e).1
  rcases h with h|⟨r,h,rfl⟩ <;> rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem active (w : Stock) (t : Nat) : (plan w).clock t=false ↔
    ∃n q u,w n=some q ∧ pulse q u ∧ t=start n+u := by
  rw [Plan.fire]
  constructor
  · rintro (a|⟨s,_,a,rfl⟩)
    · obtain ⟨n,q,u,g,h,rfl⟩ := (ask w _).mp a
      exact ⟨n,q,u,g,Or.inl h,rfl⟩
    obtain ⟨n,q,u,g,h,rfl⟩ := (ask w _).mp a
    exact ⟨n,q,u+8,g,Or.inr ⟨u,h,rfl⟩,by omega⟩
  rintro ⟨n,q,u,g,h,rfl⟩
  rcases h with z|⟨d,z,rfl⟩
  · exact Or.inl (issue g z)
  exact Or.inr ⟨_,rfl,issue g z,by omega⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
