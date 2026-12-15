import Rule30.DoubleRelayFoldDecode

/-!
The elapsed time and starting values are absent from the decoder.
A capacity and a right support bound suffice to read the complete
current configuration, including the exact program label.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At flow low Bounded position)

def decode (ds : Tape) (q : Bool) := if ds=[] then final q else parse ds q

def read (m : Nat) (x : Row) (b : Nat) :=
  let d := position m x b
  let k := (d-b)/13
  let u := Wire.localRow m k x
  if d<b then final false else decode (Wire.inspect u k) (u 0)

variable {m b i : Nat} {x : Row} {ds : Tape} {q : Bool} {s z : State}

theorem readAt (h : At m x ds q) (u : Bounded m x b) :
    read m x b=decode ds q := by
  have e : position m x b=13*ds.length+b := by
    rw [h.east.locate (by unfold Wire.right;omega) u]
    have l := h.le
    unfold Wire.right;omega
  have g := h.gate
  have k := h.inspect
  unfold Wire.view at g k
  simp only [read,e,if_neg (show ¬13*ds.length+b<b by omega),Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0<13),k,g]

theorem Live.read (h : Live m s x) (u : Bounded m x b) : Fold.read m x b=s := by
  cases h with
  | @active k q i x l h =>
    have a : At m x (k.suffix i) (k.gate q i) := h
    have ne : k.suffix i≠[] := by
      intro e
      have d := congrArg List.length e
      rw [Part.suffix,List.length_append,List.length_drop,k.length,List.length_nil] at d
      omega
    rw [readAt a u,decode,if_neg ne,Part.decode q l]
  | settled h => rw [readAt h u];rfl
  | silent e l _ =>
    have g := e.locate (by unfold Wire.right at *;omega) u
    simp only [Fold.read,g]
    rw [if_pos (by
      have p := e.top
      by_cases a : b=0
      · subst b;rw [u _ (by omega)] at p;contradiction
      omega)]

theorem Live.unique (h : Live m s x) (v : Live m z x) : s=z := by
  have e : ∃ j,Bounded m x j := by
    cases h with
    | active _ a => exact ⟨0,At.bounded a⟩
    | settled a => exact ⟨0,a.bounded⟩
    | @silent x j u _ _ => exact ⟨(j-Wire.right m 0).toNat,fun i hi => u.far i (by omega)⟩
  obtain ⟨_,b⟩ := e
  exact (h.read b).symm.trans (v.read b)

theorem Live.follow (h : Live m s x)
    (e : ∀ j<i,¬stopped table (iterateSource (step table) s j)) :
    Live m (iterateSource (step table) s i) (run x (13*i)) := by
  induction i generalizing s x with
  | zero => exact h
  | succ i ih =>
    rw [iterateSource,Nat.mul_succ,Nat.add_comm,run_add]
    apply ih (h.advance (e 0 (by omega))).1
    intro j l
    exact e (j+1) (by omega)

theorem trace (a y i : Nat)
    (e : ∀ j<i,¬stopped table (iterateSource (step table) (begin a y) j)) :
    read (width a y) (run (input a y) (13*i)) (13*i)=iterateSource (step table) (begin a y) i := by
  have r := start (supply a y)
  rw [Part.initial] at r
  apply (r.follow e).read
  have g := (supply a y).east.run (13*i)
  intro j hj
  exact g.far j (by unfold Wire.right at *;omega)

end Rule30.Two.Feedback.Five.Watch.Fold
