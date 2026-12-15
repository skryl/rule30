import Rule30.DoubleRelayMassView

/-!
A single-row reader. Only the two rate wires at the next 130-tick
boundary are used to recover interior instructions. At a boundary
itself the two current sites suffice.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (Job work low probe center Ready)
open RelayRadix (Digit spin)
open Recurrent

variable {j : Job} {a : Digit} {n t w b d : Nat} {x z : Row}

def checkpoint (j : Job) (a : Digit) (t : Nat) :=
  if t<count j a then some (iterateSource perform (source j a) t)
  else if j.done && t==1 then some (finish a) else none

def inspect (j : Job) (z : Row) (c : Int) (t : Nat) : Option (Config PC) :=
  if t=0 then some (source j (probe z c))
  else if j.done then
    if t=1 then some ⟨if run z 129 (c-60+7) then PC.sink else PC.stop,0,0⟩ else none
  else if 24≤t then none
  else
    let f := probe (run z (130-t)) (c-60)
    checkpoint j (RelayDigit.unmask j f) t

theorem read (v : Ready tape j a d x) (_l : t<j.duration ∨ j.done=true) :
    inspect j (run (RelayDigit.board j d x) t) (center j d) t=checkpoint j a t := by
  have e := duration j a
  rw [inspect]
  split
  · rename_i s;rw [s,run,v.observe,checkpoint,if_pos e.1,iterateSource]
  rename_i f
  split
  · rename_i m
    rw [checkpoint,(finalStep j a m).2.1,if_neg (show ¬t<1 by omega),m]
    split
    · rename_i r
      rw [r,← run_add,show 1+129=130 from rfl,v.final m]
      change some (Config.mk (if !spin.accept a then PC.sink else PC.stop) 0 0)=some (finish a)
      unfold finish final;cases spin.accept a <;> rfl
    simp_all
  rename_i g
  have s : j.done=false := by simpa using g
  split
  · rw [checkpoint,if_neg (by omega),s];rfl
  dsimp only
  rw [← run_add,show t+(130-t)=130 by omega]
  cases u : j.turn with
  | none => rw [v.idle s u,RelayDigit.unmask,u]
  | some r =>
    rw [(v.decision s u).1,RelayDigit.unmask,u]
    exact congrArg (fun k => checkpoint j k t) (RelayDigit.cancel r a)

def currentAt (z : Row) (d : Nat) (j : Job) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then currentAt z d j.next (t-j.duration)
  else inspect j z (center j d) t
termination_by j.rank
decreasing_by exact j.decreases _h.1

def expected (j : Job) (a : Digit) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then expected j.next (j.apply tape a) (t-j.duration)
  else checkpoint j a t
termination_by j.rank
decreasing_by exact j.decreases _h.1

theorem exactAt {j : Job} {a : Digit} {x : Row} (v : Ready tape j a d x) (t : Nat) :
    currentAt (run (RelayDigit.board j d x) t) d j t=expected j a t := by
  rw [currentAt,expected]
  split
  · rename_i u
    have r : run (RelayDigit.board j d x) t=
        run (RelayDigit.board j.next d (frame x (RelayDigit.command tape j).cost)) (t-j.duration) := by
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

theorem exact (w : Nat) (a : Digit) (u : t≤RelayDigit.horizon w)
    (l : RelayDigit.tag (RelayDigit.size tape w) w+t≤b) :
    current (run (row w a) t) b=expected (work w) a t := by
  rw [row,RelayDigit.installed,current,RelayDigit.geometry _ _ _ u l]
  dsimp only
  rw [show RelayDigit.size tape w-10*RelayDigit.slots (work w)-106=
      RelayDigit.pad (RelayDigit.train tape (work w)) by
      unfold RelayDigit.size RelayDigit.extent;omega]
  exact exactAt (RelayDigit.prepared tape w a) t

end Rule30.Two.RelayMass
