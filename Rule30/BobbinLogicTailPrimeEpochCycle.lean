import Rule30.BobbinLogicTailPrimeEpochCycleBits
import Rule30.BobbinLogicTailPrimeEpochCycleTrace

/-!
A controller is the prefix through the rightmost difference between
two east-moving frames separated by p·2^k ticks. The last controller
bit is complemented by this shift. Its boundary histories distinguish
2^(k+1) different suffix operations. Taking one extra p-tick beat per
command advances to the next operation without resetting the prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r p k i j : Nat}

def Drive (x : Row) (r p k : Nat) :=
  Rightmost x (frame x (p*2^k)) (-↑r)

def duration (p k : Nat) := p*(2^(k+1)+1)
def code (x : Row) (r p k i : Nat) := history x r (p*i) (duration p k)
def action (x : Row) (r p k i : Nat) := fillTrace (code x r p k i)

theorem Drive.positive (h : Drive x r p k) : 0<p := by
  cases p with
  | zero => simp [Drive,Rightmost,Ruler.origin] at h
  | succ => omega

theorem Drive.length (h : Drive x r p k) : 0<duration p k :=
  Nat.mul_pos h.positive (Nat.succ_pos _)

theorem Drive.half (h : Drive x r p k) (t : Nat) :
    Rightmost (frame x t) (frame x (t+p*2^k)) (-↑r) := by
  rw [Nat.add_comm t,Ruler.add]
  exact Ruler.front h t

theorem Drive.anti (h : Drive x r p k) : Anti (fun i => frame x (p*i) (-↑r)) k := by
  intro i
  dsimp only
  rw [Nat.mul_add]
  exact (h.half (p*i)).1.symm

theorem Drive.period (h : Drive x r p k) (t : Nat) :
    Through (frame x t) (frame x (t+p*2^(k+1))) r := by
  rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add,←Nat.add_assoc]
  have a := h.half t
  have b := h.half (t+p*2^k)
  intro z l
  by_cases q : -↑r<z
  · exact (a.2 _ q).trans (b.2 _ q)
  have f := a.1
  have g := b.1
  rw [show z= -↑r by omega]
  exact (show ∀a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ f g

theorem Drive.rotate (h : Drive x r p k) (i : Nat) :
    Through (frame x (p*(i+1))) (frame x (p*i+duration p k)) r := by
  rw [duration,Nat.mul_add,Nat.mul_one,Nat.mul_succ,
    show p*i+(p*2^(k+1)+p)=p*i+p+p*2^(k+1) by omega]
  exact h.period _

theorem Drive.wrap (h : Drive x r p k) (i : Nat) :
    code x r p k (i+2^(k+1))=code x r p k i := by
  rw [code,code,offset,offset x r (p*i),Nat.mul_add]
  exact ((h.period _).equal _ _).symm

theorem Drive.unique (h : Drive x r p k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (e : code x r p k i=code x r p k j) : i=j := by
  apply h.anti.separate a b
  intro t l
  rw [Nat.mul_add,Nat.mul_add]
  exact extract e (Nat.mul_lt_mul_of_pos_left (by omega : t<2^(k+1)+1) h.positive)

theorem Drive.distinct (h : Drive x r p k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) : action x r p k i≠action x r p k j := by
  intro e
  exact l (h.unique a b (History.faithful fun s => congrFun e s))

/-- Lists of commands, with the latest action at the head. The
identity of operations in this theorem means equality on all data. -/
def pack (x : Row) (r p k : Nat) : List (Fin (2^(k+1))) → Trace
  | [] => []
  | i::v => code x r p k i.val ++ pack x r p k v

theorem Drive.unpack (h : Drive x r p k) (v w : List (Fin (2^(k+1))))
    (e : pack x r p k v=pack x r p k w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons j w =>
      have g := congrArg List.length e
      rw [pack,pack,List.length_nil,List.length_append,code,span] at g
      have := h.length
      omega
  | cons i v ih =>
    cases w with
    | nil =>
      have g := congrArg List.length e
      rw [pack,pack,List.length_nil,List.length_append,code,span] at g
      have := h.length
      omega
    | cons j w =>
      rw [pack,pack] at e
      obtain ⟨a,b⟩ := List.append_inj e (by rw [code,code,span,span])
      rw [ih w b,Fin.ext (h.unique i.isLt j.isLt a)]

theorem Drive.free (h : Drive x r p k) (v w : List (Fin (2^(k+1))))
    (e : ∀s,fillTrace (pack x r p k v) s=fillTrace (pack x r p k w) s) : v=w :=
  h.unpack v w (History.faithful e)

theorem joined (a b : Trace) (s : Tape) :
    fillTrace (a++b) s=fillTrace a (fillTrace b s) := by
  induction a with
  | nil => rfl
  | cons t a ih => rw [List.cons_append,fillTrace,ih,fillTrace]

theorem Drive.noncommuting (h : Drive x r p k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) : ∃s, action x r p k i (action x r p k j s) ≠
      action x r p k j (action x r p k i s) := by
  apply Classical.byContradiction
  intro z
  have e : code x r p k i ++ code x r p k j = code x r p k j ++ code x r p k i := by
    apply History.faithful
    intro s
    rw [joined,joined]
    exact Classical.byContradiction fun q => z ⟨s,q⟩
  exact l (h.unique a b (List.append_inj e (by rw [code,code,span,span])).1)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
