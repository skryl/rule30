import Rule30.QuickStopShelfResult

/-! Arbitrary data beyond an explicit finite initial radius
cannot alter the onset, permanence or absence of the report.
The scope of this bound is the eight installed prefixes. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Port.Queue (Stable quiet)

theorem payloadChange (h : Head) (p u : Word) :
    Flare.Copy.flip (start ⟨h,p++false::u⟩) (4096+2*↑p.length)=start ⟨h,p++true::u⟩ := by
  funext i
  rw [Flare.Copy.flip,start,start]
  dsimp only [endAt]
  rw [padded,padded,pad,pad,List.length_append,List.length_append,
    List.length_cons,List.length_cons,List.length_cons,List.length_cons]
  have y := length p
  by_cases l : i<4096
  · rw [if_neg (by omega),if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases a : i=4096+2*↑p.length
  · subst i
    rw [if_pos rfl,if_neg (by omega),if_neg (by omega),
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show ((4096:Int)+2*↑p.length-4096).toNat-(pad p).length=0 by omega]
    rfl
  rw [if_neg a]
  by_cases v : (i-4096).toNat<(pad p).length
  · rw [List.getElem?_append_left v,List.getElem?_append_left v]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  obtain ⟨m,e⟩ : ∃ m,(i-4096).toNat-(pad p).length=m+1 :=
    ⟨(i-4096).toNat-(pad p).length-1,by omega⟩
  rw [e,List.getElem?_cons_succ,List.getElem?_cons_succ]

def radius (s : Tape) := (if hot s then 27 else 35)+11*count s

theorem radii (s : Tape) : 27≤radius s ∧ radius s≤808 ∧
    (hot s=false → radius s=464) := by
  unfold radius hot count
  cases s.h with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem sealed (s : Tape) {x : Row} (h : ∀ i≤(radius s:Int),x i=start s i) :
    (∀ t,alarm.fires (run x t) ↔ hot s=true ∧ t=date s) ∧
    (hot s=false → Stable x) ∧
    (hot s=true → (∀ t<date s,run x t 3=idle t) ∧
      ∀ t,date s≤t → ∃ d,d<34 ∧ run x (t+d) 3≠run x (t+d+11) 3) := by
  have m := radii s
  have a : Primed x := by
    constructor
    · intro j
      rw [h _ (by omega),(ready s).1]
    rw [←(ready s).2]
    apply Twenty.equal_mod
    intro i l
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,h _ (by omega)]
  have u : Upper x (radius s) (load s.h) := by
    intro i v
    rw [h _ (by omega)]
    exact east s (by omega) i v
  unfold radius at u
  cases w : hot s
  · rw [w] at u
    have v := quiet a u ((checked s).2.2 w)
    exact ⟨fun t => iff_of_false (v.none a t) (fun g => Bool.false_ne_true g.1),
      fun _ => v,fun g => False.elim (Bool.false_ne_true g)⟩
  rw [w] at u
  have b := (checked s).1
  have g := (checked s).2.1 w
  have p := a.positive (w:=27) u (by decide) b (by rw [g];decide)
  have f := a.break_at p
  have e : arrival x (count s)=date s := by
    rw [arrival,choice,delay,a.prefix (w:=27) u (by decide) b (Nat.le_refl _),g,date];omega
  rw [e] at f
  refine ⟨?_,fun y => False.elim (Bool.false_ne_true y.symm),fun _ => ⟨f.1,f.2.2⟩⟩
  intro t
  simp only [true_and]
  rw [←f.2.1,alarm,Port.Queue.alarm,a.armed.spot,a.armed.exact_word]
  rfl

end Rule30.Quick.Stop.Free.Port.Shelf
