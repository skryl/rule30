import Rule30.RawLaunch

/-!
An arbitrary finite program of outward-and-returning NAND and hold
instructions can end at the continuously watched fixed alarm. Its
input cells are four consecutive raw sites. No finite horizon is
needed to interpret the detector.
-/
namespace Rule30.ReflectAlarm
open Motion Reflect
open ReturnMemory (destination)
open FastReturn (rail alarm)
open RawLaunch (payload row value)

def time (u : List Cmd) := 30+duration u
def length (u : List Cmd) := 3*time u+19
def origin (u : List Cmd) : Int := 6*↑(length u)
def finish (u : List Cmd) := time u+10*length u

def receiver (u : List Cmd) := rail destination (length u)
def tape (u : List Cmd) := program (receiver u) u
def seed (u : List Cmd) (v : Fin 16) := row (origin u) (tape u) v

theorem live (u : List Cmd) (v : Fin 16) :
    Live (run (seed u v) 30) (origin u) (value v) (tape u) :=
  (RawLaunch.prepared _ _ _).loaded

theorem intermediate (u w : List Cmd) (v : Fin 16) :
    run (seed (u++w) v) (30+duration u) (origin (u++w)+1)=answer u (value v) := by
  rw [run_add]
  exact (at_boundary u w (live _ v)).read

theorem connected (u : List Cmd) (v : Fin 16) :
    FastReturn.Ready (run (seed u v) (time u)) (length u) (answer u (value v)) := by
  have p := live u v
  unfold tape at p
  have e := p.execute
  rw [←run_add] at e
  exact ⟨e.left,e.data⟩

theorem reports (u : List Cmd) (v : Fin 16) (t : Nat) :
    alarm.fires (run (seed u v) t) ↔
      finish u≤t ∧ (t-finish u)%17=0 ∧ answer u (value v)=true := by
  have p := connected u v
  have e : length u=3*time u+18+1 := by unfold length;omega
  unfold finish
  rw [e] at p ⊢
  exact FastReturn.handoff p (Nat.le_refl _) t

theorem detects (u : List Cmd) (v : Fin 16) :
    alarm.eventually (seed u v) ↔ answer u (value v)=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((reports u v _).mp h).2.2
  intro h
  exact ⟨finish u,(reports u v _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem nand (v : Fin 16) :
    alarm.eventually (seed [] v) ↔ v.val≠15 := by
  rw [detects,answer,value,decide_eq_true_eq]

theorem conjunction (v : Fin 16) (n : Nat) :
    alarm.eventually (seed [⟨Gate.test true,n⟩] v) ↔ v.val=15 := by
  rw [detects,answer,answer,Cmd.act,Gate.nand_ok]
  simp [value]

def overhead (c : Cmd) :=
  1446*c.radius+2888+1439*c.outward+144*c.gate.script.length+7

def span : List Cmd → Nat
  | [] => 0
  | c::u => span u+overhead c

def size (u : List Cmd) := 4626+1446*length u+span u

variable {y : Tape} {a : Nat}

private theorem tail_rail (h : Tailed y a) (m : Nat) : Tailed (rail y m) (a+1446*m) := by
  induction m with
  | zero => simpa [rail] using h
  | succ m ih =>
    rw [show a+1446*(m+1)=a+1446*m+144*10+6 by omega]
    exact (ih.code_of FastReturn.glide).place_of FastReturn.shoulder

private theorem tail_bend (h : Tailed y a) :
    Tailed (ReturnMemory.reverseAt y) (a+2888) := by
  rw [show a+2888=a+144*14+8+144*6 by omega]
  exact ((h.code_of ReturnMemory.back).place_of ReturnMemory.join).code_of ReturnMemory.turn

private theorem tail_out (h : Tailed y a) (k : Nat) :
    Tailed (ReturnMemory.departing (ReturnMemory.reverseAt y) k) (a+2888+1439*k) := by
  induction k with
  | zero => exact tail_bend h
  | succ k ih =>
    let n := a+2888+1439*k-1
    rw [show a+2888+1439*k=n+1 by unfold n;omega] at ih
    rw [show a+2888+1439*(k+1)=n+144*10 by unfold n;omega]
    exact ih.omit_of.code_of ReturnMemory.forward

private theorem tail_program (h : Tailed y a) (u : List Cmd) :
    Tailed (program y u) (a+span u) := by
  induction u with
  | nil => exact h
  | cons c u ih =>
    have p := tail_out (tail_rail ih c.radius) c.outward
    have e : c.gate.rear.length+c.gate.front.length=7 := by cases c.gate <;> rfl
    rw [span,show a+(span u+overhead c)=a+span u+1446*c.radius+2888+
      1439*c.outward+c.gate.rear.length+144*c.gate.script.length+
      c.gate.front.length by unfold overhead;omega]
    exact ((p.place_of c.gate.rear).code_of c.gate.script).place_of c.gate.front

theorem background (u : List Cmd) : Tailed (RawLaunch.left (tape u)) (size u) := by
  have h : Tailed destination 296 := fun _ => rfl
  have p := tail_bend (tail_program (tail_rail h (length u)) u)
  rw [show size u=296+1446*length u+span u+2888+2+144*10 by unfold size;omega]
  exact (p.place_of RawLaunch.pad).code_of RawLaunch.launch

def nibble (w : List Bool) : Fin 16 :=
  ⟨(w[0]?.getD false).toNat+2*(w[1]?.getD false).toNat+
      4*(w[2]?.getD false).toNat+8*(w[3]?.getD false).toNat,by
    have e (b : Bool) : b.toNat≤1 := by cases b <;> decide
    have := e (w[0]?.getD false)
    have := e (w[1]?.getD false)
    have := e (w[2]?.getD false)
    have := e (w[3]?.getD false)
    omega⟩

def arrange (size : List Cmd → Nat) (load : List Bool → List Cmd) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w :=
    let u := load (w.drop 4)
    origin u+11-↑(size u)
  data w :=
    let u := load (w.drop 4)
    List.ofFn fun i : Fin (size u+13) =>
      seed u (nibble w) (origin u+11-↑(size u)+i.val)

private theorem realize (size : List Cmd → Nat) (positive : ∀ u, 0<size u)
    (bg : ∀ u, Tailed (RawLaunch.left (tape u)) (size u)) (load : List Bool → List Cmd) (w : List Bool) :
    (arrange size load).row w=seed (load (w.drop 4)) (nibble w) := by
  funext i
  simp only [Encoding.row,arrange,List.length_ofFn]
  split
  · have pos : 0<size (load (w.drop 4)) := positive _
    rw [Latched.left_at,←bg (load (w.drop 4))]
    simp only [seed,row,if_pos (by omega : i≤origin (load (w.drop 4))+10)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  simp only [Period.read,seed,row,if_neg (by omega : ¬i≤origin (load (w.drop 4))+10),
    if_neg (by omega : ¬i≤origin (load (w.drop 4))+23)]
  simp

def encoding := arrange size

theorem physical (load : List Bool → List Cmd) (w : List Bool) :
    (encoding load).row w=seed (load (w.drop 4)) (nibble w) :=
  realize size (by intro u; unfold size;omega) background load w

theorem accepts (load : List Bool → List Cmd) (w : List Bool) :
    alarm.eventually ((encoding load).row w) ↔
      answer (load (w.drop 4)) (value (nibble w))=true := by
  rw [physical,detects]

end Rule30.ReflectAlarm
