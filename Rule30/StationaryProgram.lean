import Rule30.StationaryAlarm

namespace Rule30.Stationary

variable {x y : Row} {b : Bool} {os : List Op} {o : Op}

def Op.pulse (o : Op) := List.ofFn fun i : Fin o.ticks => o.bit i.val

def signal : List Op → List Bool
  | [] => []
  | o :: os => o.pulse ++ signal os

/-- A final implicit read-and-clear is followed by permanent silence. -/
def reports : List Op → Bool → Nat → Prop
  | [], b, t => t=3 ∧ b=true
  | o :: os, b, t =>
    if t < o.ticks then (t=3 ∧ o.ask=true ∧ b=true)
    else reports os (o.write b) (t-o.ticks)

def Synced (x : Row) (os : List Op) :=
  ∀ t, run x t 0 = (signal os)[t]?.getD true

theorem Synced.head (s : Synced x (o::os)) : Drives x o := by
  intro t ht
  have lt : t < o.pulse.length := by simpa [Op.pulse]
  rw [s,signal,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  simp only [Op.pulse,List.getElem_ofFn,Option.getD_some]

theorem Synced.tail (s : Synced x (o::os)) : Synced (run x o.ticks) os := by
  intro t
  have len : o.pulse.length = o.ticks := List.length_ofFn
  rw [←run_add,s,signal,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]

theorem Synced.zero (s : Synced x []) : ∀ t, run x t 0 = true := by
  intro t
  rw [s,signal]
  simp

theorem Synced.last (s : Synced x []) : Synced x [.read false] := by
  intro t
  rw [s.zero,signal,signal,List.append_nil]
  by_cases lt : t < (Op.read false).pulse.length
  · rw [List.getElem?_eq_getElem lt]
    simp only [Op.pulse,List.getElem_ofFn,Option.getD_some,Op.bit]
    simp
  rw [List.getElem?_eq_none (by omega)]
  rfl

private theorem quiet (s : Synced x []) (v : Ready x false) (t : Nat) :
    Masked (run x t) ∧ ¬alarm.fires (run x t) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    have h := v.execute s.last.head
    by_cases lt : t < (Op.read false).ticks
    · simpa using h.2 t lt
    have r := ih (t-(Op.read false).ticks) (by simp only [Op.ticks] at *;omega) s.last.tail h.1
    rw [←run_add, Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at r
    exact r

theorem Synced.report (s : Synced x os) (v : Ready x b) (t : Nat) :
    Masked (run x t) ∧ (alarm.fires (run x t) ↔ reports os b t) := by
  induction os generalizing x b t with
  | nil =>
    have h := v.execute s.last.head
    by_cases lt : t < (Op.read false).ticks
    · simpa [reports,Op.ask] using h.2 t lt
    have r := quiet s.last.tail h.1 (t-(Op.read false).ticks)
    rw [←run_add, Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at r
    change ¬t<32 at lt
    simpa [reports,show t≠3 by omega] using r
  | cons o os ih =>
    have h := v.execute s.head
    by_cases lt : t<o.ticks
    · simpa [reports,lt] using h.2 t lt
    have r := ih s.tail h.1 (t-o.ticks)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at r
    simpa [reports,lt] using r

def Same (x y : Row) := ∀ i : Int, i ≤ 0 → x i = y i

theorem Same.next (h : Same x y) (a : Masked x) (b : Masked y) :
    Same (step x) (step y) := by
  intro i hi
  by_cases hi' : i=0
  · subst i
    have k := h 0 (by decide)
    cases u : y 0 with
    | false =>
      have j := a (k.trans u)
      have l := b u
      rw [step,step,h _ (by decide),k,Int.zero_add,j,l]
    | true =>
      rw [step,step,h _ (by decide),k,u]
      simp [localRule]
  rw [step,step,h _ (by omega),h _ hi,h _ (by omega)]

theorem Same.move (h : Same x y) (t : Nat)
    (a : ∀ j<t, Masked (run x j)) (b : ∀ j<t, Masked (run y j)) :
    Same (run x t) (run y t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact (ih (by intros;apply a;omega) (by intros;apply b;omega)).next
      (a t (by omega)) (b t (by omega))

private theorem Same.trace (h : Same x y) (t : Nat) (e : ∀ j<t, run x j 0=true) :
    Same (run x t) (run y t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have m := ih (by intros;apply e;omega)
    have a := e t (by omega)
    have b := (m 0 (by decide)).symm.trans a
    exact m.next (by unfold Masked;rw [a];simp) (by unfold Masked;rw [b];simp)

theorem Drives.copy (s : Drives x o) (h : Same x y) : Drives y o := by
  intro t ht
  have m := h.trace t (by
    intro j hj
    rw [s j (by omega)]
    cases o <;> simp [Op.ticks] at ht <;> simp [Op.bit] <;> omega)
  exact (m 0 (by decide)).symm.trans (s t ht)

theorem Synced.copy {a : Bool} (s : Synced x os)
    (u : Ready x a) (v : Ready y b) (h : Same x y) : Synced y os := by
  induction os generalizing x y a b with
  | nil =>
    intro t
    exact ((h.trace t (fun j _ => s.zero j)) 0 (by decide)).symm.trans (s t)
  | cons o os ih =>
    have d := s.head.copy h
    obtain ⟨u',um⟩ := u.execute s.head
    obtain ⟨v',vm⟩ := v.execute d
    have sync := ih s.tail u' v' (h.move _ (fun j hj => (um j hj).1) (fun j hj => (vm j hj).1))
    intro t
    by_cases lt : t<o.ticks
    · rw [d t lt,←s t,s.head t lt]
    have m := sync (t-o.ticks)
    have m' := s.tail (t-o.ticks)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at m m'
    exact m.trans (m'.symm.trans (s t))


theorem Synced.cons (d : Drives x o) (s : Synced (run x o.ticks) os) :
    Synced x (o::os) := by
  intro t
  have len : o.pulse.length = o.ticks := List.length_ofFn
  rw [signal]
  by_cases lt : t<o.ticks
  · have m : t<o.pulse.length := by omega
    rw [d _ lt,List.getElem?_append_left m,List.getElem?_eq_getElem m]
    simp only [Op.pulse,List.getElem_ofFn,Option.getD_some]
  have e := s (t-o.ticks)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at e
  rw [List.getElem?_append_right (by omega),len,e]

def warm (os : List Op) := .flip :: .flip :: os

def controller (os : List Op) :=
  Stream.encode.row (signal (warm os))

private theorem controller_sync (os : List Op) : Synced (controller os) (warm os) :=
  (Stream.stream _).2

private def trial : Nat → Row
  | 0 => fun i => decide (i=0)
  | t+1 => fun i => if i=0 then decide ((t+1)%4≠3) else step (trial t) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem trial_ok : Ready (trial 8) false ∧
    ∀ t : Fin 8, Masked (trial t.val) := by
  constructor
  · unfold Ready Center.Cycle.Member
    decide +kernel
  · unfold Masked
    decide +kernel

private theorem warm_ok (os : List Op) :
    Ready (run (controller os) 8) false ∧
    ∀ t<8, Masked (run (controller os) t) := by
  have one := (controller_sync os).head
  have two := (controller_sync os).tail.head
  have e (t : Nat) (ht : t≤8) (i : Int) (hi : 0≤i) (m : i=0 → t<8) :
      run (controller os) t i = trial t i := by
    induction t generalizing i with
    | zero =>
      by_cases eq : i=0
      · subst i
        exact one 0 (by decide)
      exact (Stream.stream _).1 _ (by omega) |>.trans (by simp [trial,eq])
    | succ t ih =>
      by_cases eq : i=0
      · have h := m eq
        subst i
        simp only [trial,if_pos rfl,if_true]
        by_cases lt : t+1<4
        · rw [one _ lt,Op.bit,Nat.mod_eq_of_lt lt]
        have v := two (t+1-4) (by change _<4;omega)
        rw [←run_add,Op.ticks,Nat.add_sub_of_le (by omega),Op.bit] at v
        rw [v]
        apply decide_eq_decide.mpr
        omega
      simp only [run,trial,if_neg eq]
      rw [step,step,
        ih (by omega) _ (by omega) (by omega), ih (by omega) _ (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega)]
  refine ⟨trial_ok.1.change (fun i hi _ => e _ (by decide) _ (by omega) (by omega)),?_⟩
  intro t ht
  rw [Masked,e _ (by omega) _ (by decide) (by omega),e _ (by omega) _ (by decide) (by omega)]
  exact trial_ok.2 ⟨t,ht⟩

theorem autonomous (v : Ready x b) (h : Same (controller os) x) :
    Synced x (warm os) := by
  have sync := controller_sync os
  have u := warm_ok os
  have d := sync.head.copy h
  have r := v.execute d
  have h' := h.move 4 (fun j hj => u.2 j (by omega)) (fun j hj => (r.2 j hj).1)
  have d' := sync.tail.head.copy h'
  have r' := r.1.execute d'
  have h'' := h'.move 4 (by intro j hj;rw [←run_add];exact u.2 _ (by omega))
    (fun j hj => (r'.2 j hj).1)
  have s := sync.tail.tail.copy (by rw [←run_add];exact u.1) r'.1 h''
  exact Synced.cons d (Synced.cons d' s)


def ticks : List Op → Nat
  | [] => 0
  | o::os => o.ticks+ticks os

def result : List Op → Bool → Bool
  | [], b => b
  | o::os, b => result os (o.write b)

/-- At every command boundary the register occupies the same physical cell.
The unread program still works there. -/
theorem Synced.after (p : List Op) (s : Synced x (p++os)) (v : Ready x b) :
    Ready (run x (ticks p)) (result p b) ∧ Synced (run x (ticks p)) os := by
  induction p generalizing x b with
  | nil => exact ⟨v,s⟩
  | cons o p ih =>
    rw [List.cons_append] at s
    rw [result,ticks,run_add]
    exact ih s.tail (v.execute s.head).1

def codeFor (f : List Bool → List Op) (w : List Bool) :=
  signal (warm (f w.tail))

/-- The first bit is one raw memory site. All other input bits describe
commands, compiled without looking at that memory site. -/
def encode (f : List Bool → List Op) : Encoding where
  left := Stream.encode.left
  right := Stream.encode.right
  start w := Stream.encode.start (codeFor f w)
  data w := Stream.encode.data (codeFor f w) ++
    List.ofFn (fun j : Fin 13 => seed (w.head?.getD false) (j.val+1))

private theorem edge (w : List Bool) :
    Stream.encode.start w + ((Stream.encode.data w).length : Int) = 1 := by
  simp only [Stream.encode,List.length_ofFn,Int.natCast_add,Int.natCast_mul]
  omega

theorem left (f : List Bool → List Op) (w : List Bool) :
    Same (controller (f w.tail)) ((encode f).row w) := by
  intro i hi
  change Stream.encode.row (codeFor f w) i = _
  have e := edge (codeFor f w)
  simp only [Encoding.row,encode]
  split
  · rfl
  rename_i lo
  have m : (i - Stream.encode.start (codeFor f w)).toNat <
      (Stream.encode.data (codeFor f w)).length := by omega
  rw [dif_pos m,dif_pos (by rw [List.length_append];omega)]
  simp only [List.get_eq_getElem,List.getElem_append_left m]

theorem data (f : List Bool → List Op) (w : List Bool) :
    Ready ((encode f).row w) (w.head?.getD false) := by
  refine (initial _).change ?_
  intro i lo hi
  have e := edge (codeFor f w)
  simp only [Encoding.row,encode]
  rw [if_neg (by omega),dif_pos (by rw [List.length_append,List.length_ofFn];omega)]
  have m : (Stream.encode.data (codeFor f w)).length ≤
      (i - Stream.encode.start (codeFor f w)).toNat := by omega
  simp only [List.get_eq_getElem,List.getElem_append_right m,List.getElem_ofFn]
  congr 1
  omega

/-- No exterior signal is supplied after time zero. Two warm-up inversions
restore the initial memory. The last read, at offset 3 after the program,
clears the register and leaves the detector silent forever. -/
theorem run_program (f : List Bool → List Op) (w : List Bool) (t : Nat) :
    alarm.fires (run ((encode f).row w) t) ↔
      8 ≤ t ∧ reports (f w.tail) (w.head?.getD false) (t-8) := by
  have s := autonomous (data f w) (left f w)
  rw [((s.report (data f w) t).2)]
  by_cases h : t<4
  · simp [warm,reports,Op.ticks,Op.ask,h,show ¬8≤t by omega]
  by_cases h' : t-4<4
  · simp [warm,reports,Op.ticks,Op.ask,h,h',show ¬8≤t by omega]
  simp [warm,reports,Op.ticks,Op.write,h,h',show 8≤t by omega,Nat.sub_sub]

theorem run_prefix (f : List Bool → List Op) (w : List Bool) (p u : List Op)
    (e : f w.tail = p++u) :
    let y := run ((encode f).row w) (8+ticks p)
    Ready y (result p (w.head?.getD false)) ∧ Synced y u ∧
      y 1 = result p (w.head?.getD false) := by
  dsimp only
  have s := autonomous (data f w) (left f w)
  rw [e] at s
  have h := s.after (warm p) (os:=u) (data f w)
  have a : ticks (warm p) = 8+ticks p := by simp [ticks,warm,Op.ticks];omega
  rw [a] at h
  simp only [warm,result,Op.write,Bool.not_not] at h
  exact ⟨h.1,h.2,h.1.value⟩

private theorem postponed (n : Nat) (b : Bool) (t : Nat) :
    reports (List.replicate n .flip) b t ↔ t=4*n+3 ∧ b=decide (n%2=0) := by
  induction n generalizing t b with
  | zero => simp [reports]
  | succ n ih =>
    rw [List.replicate_succ,reports]
    by_cases lt : t<4
    · simp [Op.ticks,lt,Op.ask,show t≠4*(n+1)+3 by omega]
    rw [Op.ticks,if_neg lt,ih,Op.write]
    cases b <;> simp <;> omega

/-- A unary delay tests the parity accumulated at cell one. There is
at most one hit, and the left program is independent of the raw input b. -/
theorem delayed (b : Bool) (w : List Bool) (t : Nat) :
    alarm.fires (run ((encode (fun u => List.replicate u.length .flip)).row (b::w)) t) ↔
      t=11+4*w.length ∧ b=decide (w.length%2=0) := by
  rw [run_program,postponed]
  simp only [List.tail_cons,List.head?_cons,Option.getD_some]
  constructor <;> rintro ⟨h,k⟩
  · exact ⟨by omega,k.2⟩
  exact ⟨by omega,by omega,k⟩

end Rule30.Stationary
