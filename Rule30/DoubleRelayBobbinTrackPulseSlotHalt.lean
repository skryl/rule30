import Rule30.DoubleRelayBobbinTrackPulseSlotProgram

/-! The third generation filters the written records. The surviving
records then regenerate in complete sweeps forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
set_option Elab.async false

def ends (w : Word) := Halts CTS.next CTS.halted (initial w)
def input (w : List Pair) := w.flatMap record

theorem stable {x : CTS.Config program} (g : CTS.halted x) (m : Nat) :
    iterateSource CTS.next x m=x := by
  have e : CTS.next x=x := by unfold CTS.halted at g; rw [CTS.next,g]
  induction m with
  | zero => rfl
  | succ m ih => rw [iterateSource,e,ih]

variable {u v : Word}

theorem later {k n : Nat} (g : CTS.halted (after u k)) (e : k≤n) :
    CTS.halted (after u n) := by
  rw [show n=k+(n-k) by omega,after,add,stable g]
  exact g

theorem after_add (x : Word) (m n : Nat) :
    after x (m+n)=iterateSource CTS.next (after x m) n := add _ _ _

theorem Sweep.transfer (g : Sweep u v) : ends u ↔ ends v := by
  change (∃t,CTS.halted (after u t)) ↔ (∃t,CTS.halted (after v t))
  constructor
  · rintro ⟨n,h⟩
    have b := later (u:=u) h (show n≤u.length+n by omega)
    rw [after_add,g.result] at b
    exact ⟨n,b⟩
  rintro ⟨n,h⟩
  exact ⟨u.length+n,by rw [after_add,g.result]; exact h⟩

theorem Sweep.cycle (g : Sweep u u) (n : Nat) :
    after u (u.length*n)=initial u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after_add,ih]; exact g.result

theorem Sweep.endCycle (g : Sweep u u) : ends u ↔ u=[] := by
  constructor
  · rintro ⟨n,h⟩
    by_cases u0 : u=[]
    · exact u0
    have z := later (u:=u) h
      (Nat.le_mul_of_pos_left n (show 0<u.length by cases u <;> simp_all))
    rw [g.cycle] at z
    exact z
  rintro rfl
  exact ⟨0,rfl⟩

theorem survivors (w : List Pair) : w.flatMap keep=[] ↔ (false,true)∉w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons,List.append_eq_nil_iff,ih,List.mem_cons]
    by_cases h : a=(false,true)
    · simp [h,keep,live]
    simp [keep,h,Ne.symm h]

theorem termination (w : List Pair) : ends (input w) ↔ (false,true)∉w := by
  unfold input
  rw [(many born w).transfer,(many written w).transfer,(many kept w).transfer,
    (many repeatStep w).endCycle,survivors]

def low (w : Word) := w.map fun a => (a,false)
def select (u : Word) (a : Bool) (v : Word) := low u ++ (a,true)::low v

theorem noChoice (w : Word) (a : Bool) : (a,true)∉low w := by simp [low]

theorem choice (u v : Word) (a : Bool) :
    ends (input (select u a v)) ↔ a=true := by
  rw [termination]
  simp [select,noChoice]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
