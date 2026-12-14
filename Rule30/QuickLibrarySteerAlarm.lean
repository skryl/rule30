import Rule30.QuickLibrarySteer

/-!
A stationary window reports a leftward arrival. An intact piece of
the 137-cell background identifies the phase, including the times
between register returns. Reports are impossible on a rightward trip.
-/
namespace Rule30.Quick.Seven.Library.Steer
open Packet

def pattern (k : Nat) := if k=53 then false else base (↑k-53)
def alarm : Detector where
  start := -53
  pattern := List.ofFn (fun k : Fin 54 => pattern k.val)
  nonempty := by simp

theorem alarm_iff {x : Row} :
    alarm.fires x ↔ ∀ i : Fin 54, x (-53+↑i.val)=pattern i.val := by
  constructor
  · intro h i
    have a := h ⟨i.val,by simp [alarm]⟩
    simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a
  intro h i
  have a := h ⟨i.val,by simpa [alarm] using i.isLt⟩
  simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a

variable {j : Int} {x : Row} {east : Bool}

theorem atStation (h : Present x 0 false) : alarm.fires x := by
  apply alarm_iff.mpr
  intro i
  rw [pattern]
  split
  · rename_i e
    rw [e,show (-53:Int)+↑(53:Nat)=0 by decide,h.read.1]
  · have := i.isLt
    rw [h.below _ (by omega),wall,show -53+↑i.val-(0:Int)=↑i.val-53 by omega]

private theorem unique : ∀ r : Fin 137,
    (∀ k : Fin 7, base (↑k.val-53-↑r.val)=base (↑k.val-53)) → r.val=0 := by
  decide +kernel

private theorem aligned {s : Int} (h : ∀ i < -46, x i=wall s i)
    (e : alarm.fires x) : wall s 0=true ∧ s%137=0 := by
  have id : (s%137).toNat=0 := by
    apply unique ⟨(s%137).toNat,by omega⟩
    intro k
    have l := k.isLt
    have hit := alarm_iff.mp e ⟨k.val,by omega⟩
    change x (-53+↑k.val)=pattern k.val at hit
    rw [h _ (by omega),pattern,if_neg (by omega),wall] at hit
    change base (↑k.val-53-(↑(s%137).toNat:Int))=_
    unfold base at hit ⊢
    rwa [show (↑k.val-53-↑(s%137).toNat)%137=
      (-53+↑k.val-s)%137 by omega]
  have q : s%137=0 := by omega
  refine ⟨?_,q⟩
  rw [wall,base,show (0-s)%137=0 by omega]
  decide

private theorem timed {t : Nat} (h : Present x j east) (far : 19≤j) (lt : t<65)
    (e : alarm.fires (run x t)) : wall (j+25*↑t) 0=true ∧ (j+25*↑t)%137=0 :=
  aligned (fun i _ => h.shield _ _ (by omega)) e

private theorem low {x : Row} (h : alarm.fires x) : x 0=false := by
  have e := alarm_iff.mp h ⟨53,by decide⟩
  exact e

theorem blank {s : Int} (h : ∀ i≤0, x i=wall s i) : ¬ alarm.fires x := by
  intro e
  have q := (aligned (fun i _ => h i (by omega)) e).1
  rw [←h 0 (by decide),low e] at q
  contradiction

/-- The first three ticks move the first difference at most one site left. -/
private theorem early (h : Present x j false) (i : Int) (lt : i<j-1) :
    run x 3 i=run (wall j) 3 i := by
  by_cases far : i+3<j
  · exact light_cone (fun k _ _ => h.below k (by omega))
  have head : Has x (j-6) 6 0xc := by
    intro k hk
    rw [h.below _ (by omega),wall,show j-6+↑k-j=↑k-6 by omega]
    exact (show ∀ z : Fin 6, (0xc:Nat).testBit z.val=base (↑z.val-6) by decide) ⟨k,hk⟩
  have w := h.window
  rw [show j=j-6+↑(6:Nat) by omega] at w
  have out := (head.append w).after (m:=2) 3 (by decide)
  have bits : Has (run x 3) (j-3) 2 3 := by
    rw [show j-3=j-6+↑(3:Nat) by omega]
    exact out.replace (by decide) (by decide)
  have a := bits (i-(j-3)).toNat (by omega)
  rw [show j-3+↑(i-(j-3)).toNat=i by omega] at a
  rw [←a,run_wall,wall]
  rcases (show i=j-3 ∨ i=j-2 by omega) with rfl|rfl
  · rw [Int.sub_self,show j-3-(j+25*↑(3:Nat))= -78 by omega]
    decide
  · rw [show j-2-(j-3)=1 by omega,show j-2-(j+25*↑(3:Nat))= -77 by omega]
    decide

theorem east_quiet (h : Present x j true) (far : 19≤j) {t : Nat} (lt : t<11) :
    ¬ alarm.fires (run x t) := by
  intro e
  have eq := low e
  rw [h.shield _ _ (by omega),(timed h far (by omega) e).1] at eq
  contradiction

theorem west_quiet {n : Nat} (h : Present x (19*↑n) false) (pos : 0<n) {t : Nat} (lt : t<65) :
    ¬ alarm.fires (run x t) := by
  intro e
  obtain ⟨a,b⟩ := timed h (by omega) lt e
  have eq := low e
  have same : run x t 0=wall (19*↑n+25*↑t) 0 := by
    by_cases far : ↑t<19*(↑n:Int)
    · exact h.shield _ _ (by omega)
    have table : ∀ m : Fin 4, ∀ s : Fin 65,
        0<m.val → (19*(↑m.val:Int)+25*↑s.val)%137=0 → s.val=58 ∧ m.val=3 := by
      decide +kernel
    have case58 : t=58 ∧ n=3 := table ⟨n, by omega⟩ ⟨t,lt⟩ pos b
    rw [←run_wall,case58.1,show (58:Nat)=3+55 by decide,run_add,run_add]
    exact light_cone (fun k _ _ => early h k (by omega))
  rw [same,a] at eq
  contradiction

theorem never (h : Present x j true) (far : 19≤j) (t : Nat) :
    ¬ alarm.fires (run x t) := by
  have r := h.repeat (t/11)
  simp only [dur,move,↓reduceIte,Int.one_mul] at r
  rw [show t=11*(t/11)+t%11 by omega,run_add]
  exact east_quiet r (by omega) (by omega)

theorem arrival {n : Nat} (h : Present x (19*↑n) false) :
    alarm.fires (run x (65*n)) ∧ ∀ t<65*n, ¬ alarm.fires (run x t) := by
  constructor
  · have r := h.repeat n
    simp only [dur,move,Bool.false_eq_true,↓reduceIte,
      show 19*↑n+ -19*(↑n:Int)=0 by omega] at r
    exact atStation r
  intro t lt
  have r := h.repeat (t/65)
  simp only [dur,move,Bool.false_eq_true,↓reduceIte,
    show 19*↑n+ -19*(↑(t/65):Int)=19*(↑(n-t/65):Int) by omega] at r
  rw [show t=65*(t/65)+t%65 by omega,run_add]
  exact west_quiet r (by omega) (by omega)

/-- The source position is measured in units of nineteen on the
inbound trip and individual sites beyond the guard on the outbound trip. -/
inductive Head where
  | inbound : Nat → Head
  | outbound : Nat → Head

def next : Head → Head
  | .inbound n => .inbound (n-1)
  | .outbound n => .outbound (n+1)

def done (s : Head) := s=Head.inbound 0

def machine : Simulation next done alarm where
  Rel
    | .inbound n, x => Present x (19*↑n) false
    | .outbound n, x => Present x (19+↑n) true
  finish := by
    intro s x h done
    subst s
    exact ⟨0,atStation h⟩
  advance := by
    intro s x h open'
    cases s with
    | inbound n =>
      change Present x (19*↑n) false at h
      have hn : 0<n := Nat.pos_of_ne_zero (fun e => open' (by rw [e];rfl))
      refine ⟨65,by decide,?_,fun _ lt => west_quiet h hn lt⟩
      change Present (run x 65) (19*↑(n-1)) false
      rw [show (19:Int)*↑(n-1)=19*↑n+ -19 by omega]
      exact h.next
    | outbound n =>
      change Present x (19+↑n) true at h
      refine ⟨11,by decide,?_,fun _ lt => east_quiet h (by omega) lt⟩
      change Present (run x 11) (19+↑(n+1)) true
      rw [show (19:Int)+↑(n+1)=19+↑n+1 by omega]
      exact h.next

theorem correct {s : Head} (h : machine.Rel s x) :
    Halts next done s ↔ alarm.eventually x := machine.correct h

end Rule30.Quick.Seven.Library.Steer
