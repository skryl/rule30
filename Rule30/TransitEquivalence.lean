import Rule30.TransitExtension
import Rule30.Controlled

/-!
The converse reduction. Every finite data word can be sent to any
other by toggling the desired coordinates. Embed the entire register,
in the opposite bit order, at the start of a longer exterior.
-/
namespace Rule30.Transit
open Arithmetic

def data (m : Nat) (a : Tape) (x : X) : X :=
  ⟨fun i => if i < m then a (m-1-i) else x.val (i-m), by
    obtain ⟨n,h⟩ := x.property
    refine ⟨n+m,fun i hi => ?_⟩
    dsimp only
    rw [if_neg (by omega)]
    exact h _ (by omega)⟩

theorem next_data (m : Nat) (a : Tape) (x : X) :
    next (data m a x) = data m (act (key x) a) (next x) := by
  apply Subtype.ext
  funext i
  by_cases h : i < m
  · simp only [next,data,if_pos h,act,key]
    match e : m-1-i with
    | 0 =>
      rw [if_neg (by omega),if_neg (by omega), show i+1-m = 0 by omega,
        show i+2-m = 1 by omega]
      rfl
    | 1 =>
      rw [if_pos (by omega),if_neg (by omega),show m-1-(i+1)=0 by omega,
        show i+2-m=0 by omega]
      rfl
    | j+2 =>
      rw [if_pos (by omega),if_pos (by omega),show m-1-(i+1)=j+1 by omega,
        show m-1-(i+2)=j by omega]
      rfl
  · simp only [next,data,if_neg h]
    rw [if_neg (by omega),if_neg (by omega),show i+1-m=i-m+1 by omega,
      show i+2-m=i-m+2 by omega]

theorem steps_data (m : Nat) (a : Tape) (x : X) (t : Nat) :
    steps (data m a x) t = data m (scan (path x t) a) (steps x t) := by
  induction t generalizing a x with
  | zero => rfl
  | succ t ih =>
    rw [← steps_next,next_data,ih,path,steps_next]
    rfl

theorem translate (a b : Tape) (m : Nat) :
    ∃ w, Agree m b (scan w a) := by
  induction m with
  | zero => exact ⟨[],fun _ hi => by omega⟩
  | succ m ih =>
    obtain ⟨w,e⟩ := ih
    by_cases q : b m = scan w a m
    · refine ⟨w,fun i hi => ?_⟩
      by_cases lt : i < m
      · exact e i lt
      · rwa [show i=m by omega]
    · let p := (Controlled.stage m).x
      refine ⟨w ++ p.word (m+1),fun i hi => ?_⟩
      rw [scan_append,p.correct _ _ i hi]
      unfold Controlled.gate
      by_cases lt : i < m
      · rw [Controlled.put_other (by omega)]
        exact e _ lt
      · rw [show i=m by omega,Controlled.put_here]
        exact (show ∀ x y : Bool, x ≠ y → x = (y ^^ true) by decide) _ _ q

def reversed (m : Nat) (x : X) : Tape := fun i => x.val (m-1-i)

theorem data_agree {m : Nat} {x : X} {a : Tape}
    (e : Agree m (reversed m x) a) (z : X) : Near m x (data m a z) := by
  intro i hi
  have q := e (m-1-i) (by omega)
  unfold reversed at q
  rw [show m-1-(m-1-i)=i by omega] at q
  simp only [data,if_pos hi,q]

theorem Coverage.transitive (cov : Coverage) : Transitive := by
  intro n m x y
  let r := n+m
  let a := reversed r x
  obtain ⟨z,all⟩ := cov r
  obtain ⟨w,h⟩ := translate a (reversed r y) r
  obtain ⟨t,u⟩ := all w
  refine ⟨data r a z,t, Near.mono (data_agree (m:=r) (fun _ _ => rfl) z)
    (by unfold r;omega), ?_⟩
  rw [steps_data]
  have e : Agree r (reversed r y) (scan (path z t) a) :=
    fun i hi => (h i hi).trans (u a i hi).symm
  exact Near.mono (data_agree e _) (by unfold r;omega)

theorem coverage_iff : Coverage ↔ Transitive :=
  ⟨Coverage.transitive,Transitive.coverage⟩

theorem coverage_iff_localFlip : Coverage ↔ LocalFlip := coverage_iff.trans localFlip_iff.symm

end Rule30.Transit
