import Rule30.WatchHeadLiftStation

/-!
The input for a fixed station consists of a single 74-cell patch
with a selectable displacement. No other change to either periodic
exterior is required.
-/
namespace Rule30.HeadLift
open Packet Ruler
open HeadFuse (Pair)

def outside : Period :=
  ⟨List.ofFn fun k : Fin 450 => medium (cut 0-↑k.val-1),
    by rw [List.length_ofFn];decide⟩

def code (b : Pair) := List.ofFn fun i : Fin 74 => input b (cut 0+↑i.val)

def install (f : List Bool → Pair) (d : List Bool → Nat) : Encoding where
  left := outside
  right := HeadFuse.right
  start := fun w => cut 0-station (d w)
  data := fun w => code (f w)

def shifted (b : Pair) (d : Nat) : Row := fun j => input b (j+station d)

theorem outer (j : Int) (l : j<cut 0) :
    outside.read (cut 0-j-1).toNat=medium j := by
  simp only [Period.read,outside,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  unfold medium cut at *
  congr 2 <;> omega

theorem realization (f : List Bool → Pair) (d : List Bool → Nat) (w : List Bool) :
    (install f d).row w=shifted (f w) (d w) := by
  funext j
  let y := station (d w)
  let b := f w
  change (if j<cut 0-y then outside.read (cut 0-y-j-1).toNat else
    let k := (j-(cut 0-y)).toNat
    if h : k<(code b).length then (code b).get ⟨k,h⟩
    else HeadFuse.right.read (k-(code b).length))=input b (j+y)
  split
  · rw [input,if_pos (by omega),show cut 0-y-j-1=cut 0-(j+y)-1 by omega,outer _ (by omega)]
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show cut 0+↑(j-(cut 0-y)).toNat=j+y by omega]
  rename_i h
  simp only [code,List.length_ofFn] at h ⊢
  rw [input,if_neg (by omega),HeadFuse.over _ _ (by unfold cut at *;omega),
    show (j-(cut 0-y)).toNat-74=(j+y-17).toNat by unfold cut at *;omega]

theorem displacement (b : Pair) (d t : Nat) (j : Int) :
    run (shifted b d) t j=run (input b) t (j+station d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem moved (b : Pair) (d t : Nat) (j : Int) :
    alarm.present (shifted b d) t j ↔ alarm.present (input b) t (j+station d) := by
  rw [present,present]
  unfold Has frame
  simp only [displacement,
    show ∀ k : Nat,j-↑t+↑k+↑t+station d=j+station d-↑t+↑k+↑t by intro;omega]

theorem sampled (b : Pair) (d t : Nat) :
    Spot (shifted b d) 0 t ↔ Spot (input b) (station d) t := by
  constructor
  · rintro ⟨j,l,u,h⟩
    exact ⟨_,by omega,by omega,(moved b d t j).mp h⟩
  rintro ⟨j,l,u,h⟩
  exact ⟨j-station d,by omega,by omega,(moved _ _ _ _).mpr (by rwa [Int.sub_add_cancel])⟩

theorem fixed (f : List Bool → Pair) (d : List Bool → Nat) (w : List Bool) :
    (∃ t,Spot ((install f d).row w) 0 t) ↔ (f w).high=true := by
  rw [realization]
  simp only [sampled,window]

theorem global (f : List Bool → Pair) (d : List Bool → Nat) (w : List Bool) :
    alarm.eventually ((install f d).row w) ↔ (f w).high=true := by
  rw [realization]
  constructor
  · rintro ⟨t,j,e⟩
    exact (somewhere (f w)).mp ⟨_,_,(moved _ _ _ _).mp e⟩
  intro h
  obtain ⟨t,_,e⟩ := delivered _ h (d w)
  obtain ⟨j,_,_,q⟩ := (sampled _ _ _).mpr e
  exact ⟨t,j,q⟩

theorem late (f : List Bool → Pair) (d : List Bool → Nat) (w : List Bool)
    (h : (f w).high=true) :
    ∃ t,d w<t ∧ t<95+29*(71+d w) ∧ Spot ((install f d).row w) 0 t ∧
      ∀ u<t,¬Spot ((install f d).row w) 0 u := by
  rw [realization]
  simp only [sampled]
  exact firstWindow _ h _

theorem unbounded (n : Nat) :
    ∃ w : List Bool,∃ t,n<t ∧ Spot ((install (fun _ => trigger) List.length).row w) 0 t ∧
      ∀ u<t,¬Spot ((install (fun _ => trigger) List.length).row w) 0 u := by
  let w := List.replicate n false
  obtain ⟨t,l,_,e,q⟩ := late (fun _ => trigger) List.length w (by rfl)
  exact ⟨w,t,by simpa [w] using l,e,q⟩

end Rule30.HeadLift
