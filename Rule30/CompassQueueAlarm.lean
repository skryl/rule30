import Rule30.CompassQueueAlarmNear
import Rule30.CompassQueueAlarmRight

/-!
Every four-bit word at **every fixed integer site**, in either space
or time, is a false alarm on some nonhalting input of Queue.repeatOne.
This includes arbitrary disjunctions of those local signatures.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
open Pulse (Word)
open CTS (initial halted next)
open Plan.Packed (pack pack_bit)

theorem across_sound {x i : Nat} {ws : List Word} (hi : i<period)
    (h : (across x ws).testBit i=true) :
    ∃ w ∈ ws, x.testBit ((stamp repeatOne w+i)%period) = true := by
  induction ws with
  | nil => simp [across] at h
  | cons w ws ih =>
    rw [across,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · refine ⟨w,by simp,?_⟩
      rwa [roll_bit _ _ hi,← stamped] at h
    obtain ⟨v,hv,e⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem actual (v : Bool) (w : Word) (u n r : Nat) (hn : n<47) (hr : r<4) :
    sample v ((code repeatOne).row w) (trial v u n) (6+u) r =
      (query v n r).testBit ((stamp repeatOne w+u)%period) := by
  rw [sample,orbit,query,roll_bit _ _ (Nat.mod_lt _ positive),Nat.add_mod_mod]
  let j := n+3 - if v then 3-r else r
  have index : (6+(u:Int)+↑(dx v r))-↑(trial v u n+dt v r)=6-↑j := by
    cases v <;> simp [trial,dt,dx,j] <;> omega
  rw [index,col_bit _ _ (by unfold j; split <;> omega)]
  rw [show stamp repeatOne w + (trial v u n+dt v r) =
      (n+if v then r else 3) + (stamp repeatOne w+u) by
        cases v <;> simp [trial,dt] <;> omega]

theorem right (u : Nat) : Covered (6+u) := by
  intro v p hp
  have h : (checkAll v p).testBit (u%period) = true := by
    rw [complete v p hp,Plan.Packed.ones_bit,decide_eq_true (Nat.mod_lt _ positive)]
  obtain ⟨w,hw,a⟩ := across_sound (Nat.mod_lt u positive) h
  rw [Nat.add_mod_mod] at a
  obtain ⟨n,hn,b⟩ := anyMask_sound a
  refine ⟨w,trial v u n,of_decide_eq_true (List.mem_filter.mp hw).2,?_⟩
  intro r hr
  rw [actual _ _ _ _ _ hn hr]
  exact mask_sound (Nat.mod_lt _ positive) b r hr

theorem covered (i : Int) : Covered i := by
  by_cases h : i<6
  · intro v p hp
    obtain ⟨t,e⟩ := left i h v p hp
    exact ⟨[true],t,by simp,e⟩
  rw [show i=6+↑(i-6).toNat by omega]
  exact right _

/-- At this absolute site, every window on every row can be matched
by a window on some nonhalting input. -/
theorem mimic (v : Bool) (i : Int) (x : Row) (t : Nat) :
    ∃ (w : Word) (u : Nat), ¬Halts next halted (initial repeatOne w) ∧
      ∀ r<4, sample v ((code repeatOne).row w) u i r = sample v x t i r := by
  let f := sample v x t i
  obtain ⟨w,u,h,e⟩ := covered i v (pack f 4) (Plan.Packed.pack_lt _ _)
  refine ⟨w,u,nonempty h,?_⟩
  intro r hr
  rw [e r hr,pack_bit,decide_eq_true hr,Bool.true_and]

/-- An arbitrary Boolean acceptance condition on a four-cell spatial
or temporal sliding window, continuously armed from the initial row. -/
theorem no_window (v : Bool) (i : Int) (A : (Fin 4 → Bool) → Prop) :
    ¬∀ w, Halts next halted (initial repeatOne w) ↔
      ∃ t, A (fun r => sample v ((code repeatOne).row w) t i r.val) := by
  intro h
  obtain ⟨t,e⟩ := (h [false,false]).mp finishes
  obtain ⟨w,u,d,a⟩ := mimic v i ((code repeatOne).row [false,false]) t
  apply d
  apply (h w).mpr
  exact ⟨u,(funext (fun r : Fin 4 => a r.val r.isLt)).symm ▸ e⟩

/-- The two interior sites one tick later carry no additional
information. In particular even an arbitrary test on a 2×2 square
cannot recognize halting by its occurrence. -/
def band (A : (Fin 4 → Bool) → (Fin 2 → Bool) → Prop) (i : Int) (x : Row) (t : Nat) :=
  A (fun r => run x t (i+r.val)) (fun r => run x (t+1) (i+1+r.val))

theorem no_band (i : Int) (A : (Fin 4 → Bool) → (Fin 2 → Bool) → Prop) :
    ¬∀ w, Halts next halted (initial repeatOne w) ↔
      ∃ t, band A i ((code repeatOne).row w) t := by
  intro h
  let x := (code repeatOne).row [false,false]
  obtain ⟨t,e⟩ := (h [false,false]).mp finishes
  obtain ⟨w,u,d,a⟩ := mimic false i x t
  let y := (code repeatOne).row w
  have top (r : Nat) (hr : r<4) : run y u (i+r) = run x t (i+r) := a r hr
  have bottom (r : Fin 2) : run y (u+1) (i+1+r.val) = run x (t+1) (i+1+r.val) := by
    rw [run,run,Rule30.step,Rule30.step,
      show i+1+↑r.val-1=i+↑r.val by omega,
      show i+1+↑r.val+1=i+↑(r.val+2) by omega,
      show i+1+↑r.val=i+↑(r.val+1) by omega,
      top _ (by omega),top _ (by omega),top _ (by omega)]
  apply d
  apply (h w).mpr
  refine ⟨u,?_⟩
  change band A i y u
  rw [band,funext bottom,funext (fun r : Fin 4 => top r.val r.isLt)]
  exact e

theorem detector_false_positive (d : Detector) (small : d.pattern.length ≤ 4) :
    ∃ w, ¬Halts next halted (initial repeatOne w) ∧
      d.eventually ((code repeatOne).row w) := by
  let f (r : Nat) := (d.pattern[r]?).getD false
  obtain ⟨w,t,h,e⟩ := covered d.start false (pack f 4) (Plan.Packed.pack_lt _ _)
  refine ⟨w,nonempty h,t,?_⟩
  intro r
  have a := e r.val (by omega)
  rw [pack_bit,decide_eq_true (show r.val<4 by omega),Bool.true_and] at a
  simpa [sample,dt,dx,f,List.getElem?_eq_getElem r.isLt] using a

end Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
