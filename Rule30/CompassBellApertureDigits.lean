import Rule30.Plan.Pass

/-!
A six-phase marked cyclic tag system. At triple boundaries the
control is at either phase 0 or phase 3. A data triple is copied
only in phase 3. A separator is copied at either phase. The end
triple is copied at phase 3 and marks at phase 0.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits

abbrev Bits := List Bool

def data (b : Bool) : Bits := [b,false,false]
def unit := data true
def gap : Bits := [false,true,false]
def stop : Bits := [false,false,true]

def program : CTS.Program where
  size := 6
  positive := by decide
  rules i := match i.val with
    | 1 | 4 => gap
    | 3 => unit
    | 5 => stop
    | _ => []

def target : Rule30.Plan.Target where
  prog := program
  mark := ⟨2,by decide⟩
  width := 3
  expands := by decide
  fits := by decide +kernel

abbrev State := CTS.Config program
def start (u : Bits) : State := CTS.initial program u
abbrev At (c : State) := iterateSource CTS.next c
abbrev Mark (c : State) := target.marked c
abbrev Reaches (c : State) := Halts CTS.next Mark c

def FirstMark (c : State) (k : Nat) := Mark (At c k) ∧ ∀ j<k, ¬Mark (At c j)

inductive Clear : State → Nat → State → Prop
  | done (c : State) : Clear c 0 c
  | step {c d : State} {n : Nat} : ¬Mark c → Clear (CTS.next c) n d → Clear c (n+1) d

variable {c d e : State} {m n : Nat}

theorem Clear.add (r : Clear c m d) (s : Clear d n e) : Clear c (m+n) e := by
  induction r with
  | done => rwa [Nat.zero_add]
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih s)

theorem Clear.arrive (r : Clear c m d) (n : Nat) : At c (m+n)=At d n := by
  induction r with
  | done => rw [Nat.zero_add]
  | step _ _ ih => rw [Nat.succ_add]; exact ih

theorem Clear.quiet (r : Clear c m d) {k : Nat} (b : k<m) : ¬Mark (At c k) := by
  induction r generalizing k with
  | done => omega
  | step h _ ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih (by omega : k<_)

theorem Clear.transfer (r : Clear c m d) (s : FirstMark d n) : FirstMark c (m+n) := by
  refine ⟨by rw [r.arrive];exact s.1,?_⟩
  intro j h
  by_cases b : j<m
  · exact r.quiet b
  rw [show j=m+(j-m) by omega,r.arrive]
  exact s.2 _ (by omega)

theorem Clear.cycle (r : Clear c m c) (b : 0<m) : ¬Reaches c := by
  rintro ⟨k,g⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : k<m
    · exact r.quiet q g
    change Mark (At c k) at g
    rw [show k=m+(k-m) by omega,r.arrive] at g
    exact ih _ (by omega) g

theorem Clear.continue (r : Clear c m d) : Reaches c ↔ Reaches d := by
  constructor
  · rintro ⟨k,g⟩
    have h : m≤k := Nat.le_of_not_gt (fun a => r.quiet a g)
    change Mark (At c k) at g
    rw [show k=m+(k-m) by omega,r.arrive] at g
    exact ⟨_,g⟩
  rintro ⟨k,g⟩
  exact ⟨m+k,by change Mark (At c _);rw [r.arrive];exact g⟩

def Reads (i : Fin 6) (u : Bits) (j : Fin 6) (v : Bits) : Prop :=
  ∀ w, Clear ⟨i,u++w⟩ u.length ⟨j,w++v⟩

variable {i j k : Fin 6} {u v a b : Bits}

theorem Reads.join (p : Reads i u j v) (q : Reads j a k b) :
    Reads i (u++a) k (v++b) := by
  intro w
  rw [List.length_append,List.append_assoc,←List.append_assoc w v b]
  have g := p (a++w)
  rw [List.append_assoc] at g
  exact g.add (q (w++v))

theorem Reads.whole (p : Reads 0 u 0 v) : Clear (start u) u.length (start v) := by
  simpa only [start,CTS.initial,List.append_nil,List.nil_append] using p []

theorem empty (i : Fin 6) : Reads i [] i [] := by
  intro w
  simp only [List.nil_append,List.append_nil,List.length_nil]
  exact .done _

theorem first (b : Bool) : Reads 0 (data b) 3 [] := by
  intro w
  cases b <;> refine .step ?_ (.step ?_ (.step ?_ ?_))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,data,program]
  all_goals exact .done _

theorem other (b : Bool) : Reads 3 (data b) 0 (if b then unit else []) := by
  intro w
  cases b <;> refine .step ?_ (.step ?_ (.step ?_ ?_))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,data,program,unit]
  all_goals exact .done _

theorem sepLeft : Reads 0 gap 3 gap := by
  intro w
  refine .step ?_ (.step ?_ (.step ?_ ?_))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,gap,program]
  exact .done _

theorem sepRight : Reads 3 gap 0 gap := by
  intro w
  refine .step ?_ (.step ?_ (.step ?_ ?_))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,gap,program]
  · change (4:Fin 6)≠2; decide
  exact .done _

theorem finish : Reads 3 stop 0 stop := by
  intro w
  refine .step ?_ (.step ?_ (.step ?_ ?_))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,stop,program]
  · change (5:Fin 6)≠2; decide
  exact .done _

theorem rings (w : Bits) : FirstMark ⟨(0:Fin 6),stop++w⟩ 2 := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro j h
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · exact fun g => (by decide : (0:Fin 6)≠2) g.1
  exact fun g => (by decide : (1:Fin 6)≠2) g.1

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
