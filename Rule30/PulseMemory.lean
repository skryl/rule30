import Rule30.PulseCycle

/-!
Physical localization of a payload. Replace just one payload in the
initial program. Just before that payload is used, the two complete
rows differ only at its raw site. This includes the unread commands.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

variable {p q : Program} {i d : Nat} {x b c : Bool} {y : Row}

theorem material_later (a : p i=some b) (r : q i=some c) (rest : ∀ j, i<j → p j=q j) (lo : 991≤d) :
    material p i d=material q i d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [material.eq_1 p i d,material.eq_1 q i d,a,r,
      show width (some b)=991 by rfl,show width (some c)=991 by rfl,dif_neg (by omega),dif_neg (by omega),
        material_eq (p:=p) (q:=q) (i:=i+1) (h:=i+1) (d-991) (fun _ _ => rest _ (by omega)),show extra (some b)=0 by rfl,show extra (some c)=0 by rfl,
      show ref (some b)=ref (some c) by rfl,show ticks (some b)=ticks (some c) by rfl]
    congr 3
    funext j
    split
    · split
      · exact ih _ (by omega) (by unfold address;omega)
      rfl
    rfl

theorem material_one (a : p i=some b) (r : q i=some c)
    (rest : ∀ j, i<j → p j=q j) (ne : 0<d) :
    material p i d=material q i d := by
  by_cases lo : 991≤d
  · exact material_later a r rest lo
  rw [material.eq_1 p i d,material.eq_1 q i d,a,r,
    show width (some b)=991 by rfl,show width (some c)=991 by rfl,
    dif_pos (by omega),dif_pos (by omega)]
  change (ticket (some b)).testBit (2292-d)=(ticket (some c)).testBit (2292-d)
  have same : LowEq (ticket (some b)) (ticket (some c)) 2292 := by
    cases b <;> cases c <;> decide +kernel
  exact same.read _ (by omega)

def replace (y : Row) (b : Bool) : Row := fun j => if j= -2458 then b else y j

theorem Active.replace (a : Active p i x y) (b0 : p i=some b) (c0 : q i=some c)
    (rest : ∀ j, i<j → p j=q j) : Active q i x (Pulse.replace y c) := by
  refine ⟨⟨fun j l h => ?_,?_⟩,?_⟩
  · rw [Pulse.replace,if_neg (by omega),a.1.1 _ l h]
  · obtain ⟨k,h,g⟩ := a.1.2
    refine ⟨k,h,fun j hj => ?_⟩
    rw [Pulse.replace,if_neg (by omega),g _ hj]
  intro j hj
  by_cases eq : j= -2458
  · rw [eq,Pulse.replace,if_pos rfl,show address (-2458)=0 by decide,
        material,c0,dif_pos (by unfold width;omega)]
    cases c <;> decide +kernel
  rw [Pulse.replace,if_neg eq,a.2 _ hj]
  exact material_one b0 c0 rest (by unfold address;omega)

def SameBefore (p q : Program) (i : Nat) := ∀ j<i, p j=q j

theorem same_cost (e : SameBefore p q i) (f : Code → Nat) : cost f p i=cost f q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cost,cost,e _ (by omega),ih (fun j l => e _ (by omega))]

theorem same_active (e : SameBefore p q i) :
    ∀ j, -2457≤j → stage p (initRow p x) i j=stage q (initRow q x) i j := by
  induction i with
  | zero =>
    intro j lo
    rw [stage_zero,stage_zero,initRow,initRow,if_neg (by omega),if_neg (by omega)]
  | succ i ih =>
    have u := (initial p x).orbit i
    have v := (initial q x).orbit i
    have eq := e i (by omega)
    intro j lo
    rw [stage_next,stage_next,shift,shift,eq]
    apply light_cone
    intro k low high
    by_cases l : k< -2457
    · rw [u.2 _ l,v.2 _ l,material.eq_1 p i,material.eq_1 q i,eq,dif_pos
          (by unfold address width at *;omega),dif_pos (by unfold address width at *;omega)]
    exact ih (fun k g => e _ (by omega)) _ (by omega)

theorem only_payload (x : Bool)
    (prior : SameBefore p q i) (a : p i=some b) (r : q i=some c)
    (rest : ∀ j, i<j → p j=q j) :
    stage q (initRow q x) i=replace (stage p (initRow p x) i) c := by
  have u := (initial p x).orbit i
  have v := (initial q x).orbit i
  have z := u.replace a r rest
  funext j
  by_cases l : j< -2457
  · rw [v.2 _ l,z.2 _ l]
  rw [replace,if_neg (by omega),same_active prior _ (by omega)]

theorem physical_one (x : Bool)
    (prior : SameBefore p q i) (a : p i=some b) (r : q i=some c)
    (rest : ∀ j, i<j → p j=q j) (j : Int) :
    run (initRow q x) (cost ticks p i) j=
      if j=site p i-2 then c else run (initRow p x) (cost ticks p i) j := by
  let k := j+↑(cost width p i)-↑(cost ticks p i)
  have z := congrFun (only_payload x prior a r rest) k
  change stage _ _ _ _=replace _ _ _ at z
  unfold replace stage shift frame at z
  rw [← same_cost prior ticks,← same_cost prior width,
    show k+ -↑(cost width p i)+↑(cost ticks p i)=j by unfold k;omega] at z
  by_cases e : j=site p i-2
  · rw [if_pos (by unfold site at e;unfold k;omega)] at z
    rw [if_pos e,z]
  rw [if_neg (by unfold site at e;unfold k;omega)] at z
  rw [if_neg e,z]

end Rule30.Rotor.Front.Pulse
