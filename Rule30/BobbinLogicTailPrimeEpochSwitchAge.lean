import Rule30.BobbinLogicTailPrimeEpochSwitchWind

/-!
A clock certificate at the west edge. An initial 10 at the west
edge becomes 11 permanently after one tick. Synchronization on the
east then separates any fixed age from all others using a finite
block in the west-moving frame.
-/
namespace Rule30.Grid.Revisit.Visit.Three.SyncWest
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

structure Fresh (x : Row) : Prop where
  east : East x 11
  blank : ∀z : Int,z< -41 → x z=false
  edge : x (-41)=true
  new : x (-40)=false

variable {x : Row}

theorem evolve (x : Row) (t : Nat) (j : Int) :
    west x (t+1) j=(west x t (j-2) ^^ (west x t (j-1) || west x t j)) := by
  rw [absolute,absolute,absolute,absolute,run,step,localRule]
  rw [show j-↑(t+1:Nat)-1=j-2-↑t by omega,
    show j-↑(t+1:Nat)+1=j-↑t by omega,show j-↑(t+1:Nat)=j-1-↑t by omega]

theorem recent (x : Row) : west x 0=x := by
  funext j
  simp [absolute,run]

theorem Fresh.border (h : Fresh x) (t : Nat) :
    (∀j : Int,j< -41 → west x t j=false) ∧ west x t (-41)=true := by
  induction t with
  | zero => rw [recent];exact ⟨h.blank,h.edge⟩
  | succ t ih =>
    constructor
    · intro j l
      rw [evolve,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ l]
      rfl
    rw [evolve,ih.1 _ (by decide),ih.1 _ (by decide),ih.2]
    rfl

theorem Fresh.used (h : Fresh x) (t : Nat) : west x (t+1) (-40)=true := by
  rw [evolve,(h.border t).1 _ (by decide)]
  change (false ^^ (west x t (-41) || west x t (-40)))=true
  rw [(h.border t).2]
  rfl

theorem Fresh.unique (h : Fresh x) (t s : Nat)
    (e : Through (22*↑t) (west x t) (west x s)) : t=s := by
  induction t generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ s =>
      have q := e (-40) (by omega)
      rw [recent,h.new,h.used] at q
      contradiction
  | succ t ih =>
    cases s with
    | zero =>
      have q := e (-40) (by omega)
      rw [h.used,recent,h.new] at q
      contradiction
    | succ s => exact congrArg Nat.succ (ih _ (rollback h.east t s e))

/-- Samples -60 through 22*t in the observation frame. The twenty
    offsets absorb the small residual from preserving the wind phase. -/
def signal (x : Row) (t : Nat) (y : Row) : Bool :=
  (List.range 20).any fun u => (List.range (61+22*t)).all fun i =>
    y (↑i-60) == west x t (↑i-60+↑u)

theorem detects (h : Fresh x) (t s : Nat) (r : Fin 20) :
    signal x t (fun j => west x s (j+↑r.val))=true ↔ t=s := by
  simp only [signal,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨u,hu,hits⟩
    have eq (j : Int) (a : -60≤j) (b : j≤22*↑t) :
        west x s (j+↑r.val)=west x t (j+↑u) := by
      have e := hits (j+60).toNat (by omega)
      rwa [show ↑(j+60).toNat-60=j by omega] at e
    have same : r.val=u := by
      by_cases a : u<r.val
      · have e := eq (-41-↑r.val) (by omega) (by omega)
        rw [Int.sub_add_cancel,(h.border s).2,(h.border t).1 _ (by omega)] at e
        contradiction
      by_cases b : r.val<u
      · have e := eq (-41-↑u) (by omega) (by omega)
        rw [Int.sub_add_cancel,(h.border t).2,(h.border s).1 _ (by omega)] at e
        contradiction
      omega
    apply h.unique
    intro j l
    by_cases lo : j< -41
    · rw [(h.border t).1 _ lo,(h.border s).1 _ lo]
    have e := eq (j-↑u) (by omega) (by omega)
    rw [same,Int.sub_add_cancel] at e
    exact e.symm
  rintro rfl
  exact ⟨r,r.isLt,fun _ _ => rfl⟩

end Rule30.Grid.Revisit.Visit.Three.SyncWest
