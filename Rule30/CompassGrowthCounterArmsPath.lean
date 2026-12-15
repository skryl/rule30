import Rule30.CompassGrowthCounterArmsGuard

/-!
At every source step the current label determines the applicable
word's register profile. This includes starts with either chosen
label at a later boundary of two balanced words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms

variable {k : Nat} {p : Program k} {m : Money} {i t : Nat} {v : Bool}

theorem Good.start (e : slot k t=slot k 0) : Good p m t (candidate p m t v) :=
  ⟨fun _ => ⟨rfl,fun _ => .inl e⟩,fun g => by cases g⟩

theorem Good.step {s : State k} (g : Good p m i s) (h : Valid p) :
    let r := Two.step (machine p) s
    Good p m (i+1) r ∧ label r=transition p m i (label s) := by
  dsimp only
  by_cases f : s.pc=none
  · have d := Nat.lt_of_lt_of_le (g.dark f) (h.monotone i)
    have a : Two.step (machine p) s=s := by rw [Two.step,f,machine]
    rw [a,low s f]
    exact ⟨⟨fun u => False.elim (u f),fun _ => d⟩,by simp [transition,d]⟩
  obtain ⟨a,w⟩ := g.live f
  rw [a,h.progress]
  change Good p m (i+1) _ ∧ label _=transition p m i (label s)
  split
  · rename_i e
    obtain ⟨d,r⟩ := h.disables m i _ e
    exact ⟨⟨fun u => False.elim (u rfl),fun _ => d⟩,r.symm⟩
  rename_i e
  obtain ⟨d,r⟩ := h.permits m i _ w e
  exact ⟨⟨fun _ => ⟨rfl,r⟩,fun u => by cases u⟩,d.symm⟩

def path (p : Program k) (m : Money) (t : Nat) (v : Bool) (i : Nat) :=
  iterateSource (Two.step (machine p)) (candidate p m t v) (i-t)

theorem path_step (l : t≤i) :
    path p m t v (i+1)=Two.step (machine p) (path p m t v i) := by
  rw [path,show i+1-t=i-t+1 by omega,Stop.successor]
  rfl

theorem rests {j : Nat} (l : t≤i) (a : i≤j) (e : (path p m t v i).pc=none) :
    (path p m t v j).pc=none := by
  induction j with
  | zero => rw [show 0=i by omega];exact e
  | succ j ih =>
    by_cases b : j+1=i
    · rw [b];exact e
    have d := ih (by omega)
    rw [path_step (by omega),Two.step,d,machine]
    exact d

structure Start (p : Program k) (m : Money) (t : Nat) : Prop where
  valid : Valid p
  entry : slot k t=slot k 0
  early : t≤bound k m*(k+1)

namespace Start
variable (s : Start p m t)
include s

theorem agrees (v : Bool) (l : t≤i) : Good p m i (path p m t v i) := by
  have a : Good p m t (path p m t v t) := by
    rw [path,Nat.sub_self,iterateSource];exact Good.start s.entry
  induction i with
  | zero => rw [show 0=t by omega];exact a
  | succ i ih =>
    by_cases b : i+1=t
    · rw [b];exact a
    rw [path_step (by omega)]
    exact ((ih (by omega)).step s.valid).1

theorem connection (v : Bool) (l : t≤i) :
    label (path p m t v (i+1))=transition p m i (label (path p m t v i)) := by
  rw [path_step l]
  exact ((s.agrees v l).step s.valid).2

end Start
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
