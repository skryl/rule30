import Rule30.DoubleRelayRadixView

/-!
A table-free instruction reader. Timing comes from the three fronts
of the finite installation. During a correction, the old digit and
the physical replacement digit determine the signed adjustment.
The maximum forward cone is 389 ticks.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job work low probe center Ready)
open Recurrent

variable {h : Table} {j : Job} {a : Digit} {n t w b d : Nat} {x z : Row}

theorem Path.read {r s : Config PC} {out : Digit} (g : Path h out r n s) (l : t≤n) :
    iterateSource (perform (stub out)) r t=iterateSource (perform h) r t := by
  induction g generalizing t with
  | nil => rw [show t=0 by omega];rfl
  | more _ eq _ ih =>
    cases t with
    | zero => rfl
    | succ t => rw [iterateSource,iterateSource,← eq];exact ih (by omega)

theorem durationEq (h : Table) (j : Job) (a : Digit) :
    count (stub (j.apply (compile h) a)) j a=count h j a := by
  cases j with
  | load x y => cases x <;> cases y <;> rfl
  | pair n u =>
    rcases n with _|(_|n)
    · rw [Job.apply,Job.turn]
      change count (stub (RelayDigit.advance (compile h) false a)) _ _=_
      rw [compiled];rfl
    · rw [Job.apply,Job.turn]
      change count (stub (RelayDigit.advance (compile h) true a)) _ _=_
      rw [compiled];rfl
    rfl

def checkpoint (h : Table) (j : Job) (a : Digit) (t : Nat) :=
  if t<count h j a then some (iterateSource (perform h) (source j a) t)
  else if j.done && t==1 then some (finish h a) else none

theorem agrees (h : Table) (j : Job) (a : Digit) (l : j.done=false) (t : Nat) :
    checkpoint (stub (j.apply (compile h) a)) j a t=checkpoint h j a t := by
  rw [checkpoint,checkpoint,durationEq,l]
  split
  · rw [(table h j a l).read (by omega)]
  rfl

def inspect (j : Job) (z : Row) (c : Int) (t : Nat) : Option (Config PC) :=
  if t=0 then some (source j (probe z c))
  else if j.done then
    if t=1 then some ⟨if run z 129 (c-60+7) then PC.sink else PC.stop,0,0⟩ else none
  else if 17≤t then none
  else
    let f := probe (run z (130-t)) (c-60)
    match j.turn with
    | none => checkpoint (stub f) j f t
    | some r =>
      let out := probe (run z (390-t)) (c-180)
      checkpoint (stub out) j (RelayDigit.twist r f) t

theorem replaced (v : Ready (compile h) j a d x) (l : j.done=false)
    (r : Bool) (u : j.turn=some r) :
    probe (run (RelayDigit.board j d x) 390) (center j d-180)=j.apply (compile h) a := by
  have g := (v.next l).observe
  have k := RelayDigit.movement (compile h) l d
  rw [RelayDigit.slotCount _ u] at k
  have q := RelayDigit.shift (compile h) l x d
  rw [show j.duration=390 by rw [Job.duration,u];rfl] at q
  rw [q,show center j d-180=center j.next d by unfold center;omega]
  exact g

theorem read (v : Ready (compile h) j a d x) (_l : t<j.duration ∨ j.done=true) :
    inspect j (run (RelayDigit.board j d x) t) (center j d) t=checkpoint h j a t := by
  have e := duration h j a
  rw [inspect]
  split
  · rename_i s;rw [s,run,v.observe,checkpoint,if_pos e.1,iterateSource]
  rename_i f
  split
  · rename_i m
    rw [checkpoint,(finalStep h j a m).2.1,if_neg (show ¬t<1 by omega),m]
    split
    · rename_i r
      rw [r,← run_add,show 1+129=130 from rfl,v.final m]
      change some (Config.mk (if !h.accept a then PC.sink else PC.stop) 0 0)=some (finish h a)
      unfold finish final;cases h.accept a <;> rfl
    simp_all
  rename_i g
  have s : j.done=false := by simpa using g
  split
  · rw [checkpoint,if_neg (by omega),s];rfl
  dsimp only
  rw [← run_add,show t+(130-t)=130 by omega]
  have b := agrees h j a s t
  cases u : j.turn with
  | none =>
    rw [v.idle s u]
    rw [Job.apply,u] at b
    exact b
  | some r =>
    rw [(v.decision s u).1]
    dsimp only
    rw [RelayDigit.cancel,← run_add,show t+(390-t)=390 by omega,replaced v s r u]
    exact b

def currentAt (z : Row) (d : Nat) (j : Job) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then currentAt z d j.next (t-j.duration)
  else inspect j z (center j d) t
termination_by j.rank
decreasing_by exact j.decreases _h.1

def expected (h : Table) (j : Job) (a : Digit) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then expected h j.next (j.apply (compile h) a) (t-j.duration)
  else checkpoint h j a t
termination_by j.rank
decreasing_by exact j.decreases _h.1

theorem exactAt {j : Job} {a : Digit} {x : Row} (v : Ready (compile h) j a d x) (t : Nat) :
    currentAt (run (RelayDigit.board j d x) t) d j t=expected h j a t := by
  rw [currentAt,expected]
  split
  · rename_i u
    have r : run (RelayDigit.board j d x) t=
        run (RelayDigit.board j.next d (frame x (RelayDigit.command (compile h) j).cost)) (t-j.duration) := by
      rw [← RelayDigit.shift _ u.1,← run_add,show j.duration+(t-j.duration)=t by omega]
    rw [r]
    exact exactAt (v.next u.1) _
  rename_i u
  exact read v (by cases e : j.done <;> simp_all <;> omega)
termination_by j.rank
decreasing_by apply j.decreases;simp_all

def current (z : Row) (b : Nat) :=
  let (m,w,t) := RelayDigit.locate z b
  let j := work w
  currentAt z (m-10*RelayDigit.slots j-106) j t

theorem exact (h : Table) (w : Nat) (a : Digit) (u : t≤RelayDigit.horizon w)
    (l : RelayDigit.tag (RelayDigit.size (compile h) w) w+t≤b) :
    current (run (row h w a) t) b=expected h (work w) a t := by
  rw [row,RelayDigit.installed,current,RelayDigit.geometry _ _ _ u l]
  dsimp only
  rw [show RelayDigit.size (compile h) w-10*RelayDigit.slots (work w)-106=
      RelayDigit.pad (RelayDigit.train (compile h) (work w)) by
      unfold RelayDigit.size RelayDigit.extent;omega]
  exact exactAt (RelayDigit.prepared (compile h) w a) t

end Rule30.Two.RelayRadix
