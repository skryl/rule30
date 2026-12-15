import Rule30.WatchHeadFuseInstall

/-!
One pass of the marked bit test for any cyclic tag system.
Only the phase column and the original tape are installed.
This pass does not implement queue append or subsequent passes.
-/
namespace Rule30.HeadFuse
open Plan (Target)

def records (f : Nat → Bool) (w : List Bool) :=
  List.ofFn fun i : Fin w.length => Pair.mk (f i.val) w[i.val]

def phase (p : Target) (n : Nat) : p.Phase := ⟨n%p.prog.size,Nat.mod_lt n p.prog.positive⟩
def line (p : Target) (n : Nat) := decide (phase p n=p.mark)
def commands (p : Target) := records (line p)

theorem atSlot (f : Nat → Bool) (w : List Bool) (k : Nat) (l : k<w.length) :
    tape (records f w) k=⟨f k,w[k]⟩ := by
  rw [tape,List.getElem?_eq_getElem (by rw [records,List.length_ofFn];exact l)]
  simp only [records,List.getElem_ofFn,Option.getD_some]

theorem current (p : Target) (i : Nat) (w v : List Bool) (n : Nat) (l : n<w.length) :
    let c := iterateSource CTS.next (⟨phase p i,w++v⟩ : CTS.Config p.prog) n
    c.phase=phase p (i+n) ∧ c.tape.head?=some w[n] := by
  induction n generalizing i w v with
  | zero => cases w <;> simp [iterateSource] at l ⊢
  | succ n ih =>
    cases w with
    | nil => simp at l
    | cons a w =>
      have e : CTS.next (p:=p.prog) ⟨phase p i,(a::w)++v⟩=
          ⟨phase p (i+1),w++(v++p.emit (phase p i) a)⟩ := by
        have g : p.inc (phase p i)=phase p (i+1) := by
          apply Fin.ext
          exact Nat.mod_add_mod ..
        rw [←g]
        cases a <;> simp [CTS.next,Target.inc,Target.emit]
      rw [iterateSource,e,show i+(n+1)=i+1+n by omega]
      exact ih (i+1) w (v++p.emit (phase p i) a) (by simpa using l)

theorem marked (p : Target) (w : List Bool) (n : Nat) (l : n<w.length) :
    (tape (commands p w) n).high=true ↔
      p.marked (iterateSource CTS.next (CTS.initial p.prog w) n) := by
  have e := current p 0 w [] n l
  have q : phase p 0=⟨0,p.prog.positive⟩ := by apply Fin.ext;simp [phase]
  rw [q,List.append_nil,Nat.zero_add] at e
  rw [Target.marked,CTS.initial,e.1,e.2,commands,atSlot _ _ _ l,Pair.high]
  simp [line]

theorem pass (p : Target) (w : List Bool) :
    sensor.eventually ((install (commands p)).row w) ↔
      p.during (CTS.initial p.prog w) w.length := by
  rw [installed,source,found]
  constructor
  · rintro ⟨n,a⟩
    by_cases l : n<w.length
    · exact ⟨n,l,(marked _ _ _ l).mp a⟩
    rw [last _ _ (by rw [commands,records,List.length_ofFn];omega)] at a
    contradiction
  rintro ⟨n,l,a⟩
  exact ⟨n,(marked _ _ _ l).mpr a⟩

theorem firstMark (p : Target) (w : List Bool) (n : Nat) (l : n<w.length)
    (a : p.marked (iterateSource CTS.next (CTS.initial p.prog w) n))
    (b : ¬p.during (CTS.initial p.prog w) n) :
    let x := (install (commands p)).row w
    sensor.fires (run x (time n)) ∧ ∀ t<time n,¬sensor.fires (run x t) := by
  rw [installed,source]
  apply capture
  · apply ready
    intro k u
    cases r : (tape (commands p w) k).high with
    | false => rfl
    | true => exact False.elim (b ⟨k,u,(marked _ _ _ (by omega)).mp r⟩)
  rw [positive]
  exact (marked _ _ _ l).mpr a

def trigger (w : List Bool) := records (fun _ => true) w

theorem unbounded (n : Nat) :
    let x := (install trigger).row (List.replicate n false++[true])
    n<time n ∧ sensor.fires (run x (time n)) ∧ ∀ t<time n,¬sensor.fires (run x t) := by
  rw [installed,source]
  refine ⟨by unfold time;omega,capture _ _ ?_ ?_⟩
  · apply ready
    intro k h
    rw [trigger,atSlot _ _ _ (by simp;omega),List.getElem_append_left (by simpa),
      List.getElem_replicate]
    rfl
  rw [positive,trigger,atSlot _ _ _ (by simp),
    List.getElem_append_right (by simp)]
  simp [Pair.high]

end Rule30.HeadFuse
