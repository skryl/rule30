import Rule30.ForwardCommands

/-!
For any finite script, the two one-bit extensions give two ordinary
initial rows. At the command sample, exactly one cell differs on the
whole prefix through the next advertised window. All subsequent
allocated pairs remain different. Earlier windows agree at all ticks.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

variable (s : Pair) (p : List Bool)

theorem load_append (q : List Bool) {n : Nat} (a : n≤p.length) :
    load s (p++q) n=load s p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [load,load,List.getElem?_append_left (show n<p.length by omega),ih (by omega)]

theorem extension (b : Bool) :
    initialRow s (p++[b])=overrideAt (initialRow s p) p.length b := by
  rw [initialRow,List.length_append,show [b].length=1 by rfl,load,
      load_append s p _ (Nat.le_refl _),List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
  rfl

theorem earlier (b : Bool) (t j : Nat) (h : j<base 0 p.length+14) :
    atTime (initialRow s (p++[b])) t j=atTime (initialRow s p) t j := by
  rw [run_eq,run_eq,extension]
  exact local_steps _ _ (fun _ _ _ => localized _ _ _ _ (.inl (by omega)))

theorem single (b : Bool) (j : Nat) (h : j<span 0 (p.length+1)) :
    visible s (p++[b]) p.length 0 j=
      if j=base 0 p.length+14 then b else visible s p p.length 0 j := by
  rw [visible,visible,timed _ _ _ _ _ h,timed _ _ _ _ _ h,extension,count,
    Nat.add_zero,overrideAt,reverse_cancel,replace]
  rfl

theorem common (b : Bool) :
    stateAt s (p++[b]) p.length=stateAt s p p.length := by
  have z : base 0 p.length+110≤span 0 (p.length+1) := wider 0 (Nat.le_succ _)
  have e := (operates s (p++[b]) (Nat.le_refl p.length)).1
  have u : ports (visible s (p++[b]) p.length 0) (base 0 p.length)=
      ports (visible s p p.length 0) (base 0 p.length) := by
    rw [ports,ports,single _ _ _ _ (by omega),single _ _ _ _ (by omega),
      if_neg (by omega),if_neg (by omega)]
  exact e.symm.trans (u.trans (operates s p (Nat.le_refl _)).1)

theorem outcome (b : Bool) :
    stateAt s (p++[b]) (p.length+1)=result (stateAt s p p.length) b := by
  rw [stateAt,choice,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,common]
  rfl

theorem later_pair (b : Bool) {i : Nat} (a : p.length<i) :
    stateAt s (p++[b]) (i+1)=rotate (stateAt s (p++[b]) i) := by
  rw [stateAt,choice,List.getElem?_eq_none (by simp;omega)]
  exact computed _

theorem divergent {i : Nat} (a : p.length<i) :
    stateAt s (p++[false]) i≠stateAt s (p++[true]) i := by
  change p.length+1≤i at a
  induction a with
  | refl =>
    rw [outcome,outcome]
    have u (v : Pair) : result v false≠result v true := by
      rcases v with ⟨a,b⟩
      cases a <;> cases b <;> decide
    exact u _
  | @step k h ih =>
    rw [later_pair _ _ _ h,later_pair _ _ _ h]
    intro e
    apply ih
    rw [← loop (stateAt s (p++[false]) k),e,loop]

theorem continued {i m : Nat} (a : p.length<i) (b : i≤m) :
    ports (visible s (p++[false]) m 0) (base 0 i)≠
    ports (visible s (p++[true]) m 0) (base 0 i) := by
  rw [(operates _ _ b).1,(operates _ _ b).1]
  exact divergent s p a

end Rule30.Twin.Dual.Bank.Gate
