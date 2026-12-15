import Rule30.DoubleRelayChoiceInput
import Rule30.DoubleTimeline

/-!
A packed compiler shared by recurrent feedback programs. Concatenate
each current 19-bit command below the evolved right part and advance
13 ticks. At the end, attach 53 alternating bits per command and undo
all ticks in one scan. The result is the exact finite left patch of
the ordinary command-by-command loader.
-/
namespace Rule30.Two.Feedback.Compile
open Routing Routing.Op Packet Plan.Packed Recurrent Recurrent.Line Wall
open Rotor.Front.Pair.Compass.Switch (Strip)

/-- Any certified 13-tick command with the same 19-bit spacing. -/
structure Turn where
  cmd : Op
  safe : cmd.Safe
  ticks : cmd.ticks=13
  width : cmd.width=19

def clock : Turn := ⟨Recurrent.command,Recurrent.safe,rfl,rfl⟩
def command (q : Instruction) : Turn := ⟨op q,op_safe q,rfl,rfl⟩

def load : List Turn → Row
  | [] => stripe
  | a::as => a.cmd.load (load as)

def advance (a : Turn) (w : Nat) :=
  Double.power 13 ((w <<< 19) ||| (a.cmd.bits%2^19))

def fold : List Turn → Nat → Nat
  | [],w => w
  | a::as,w => fold as (advance a w)

def low (x : Row) (m : Nat) := pack (fun i => x (-↑m+i)) m
def target (as : List Turn) :=
  (fold as 0 <<< (53*as.length)) ||| low stripe (53*as.length)
def patch (as : List Turn) := low (load as) (72*as.length)

variable {x y : Row} {w : Nat}

private theorem append (p : LeftEq x y) (h : Strip x 0 w) (m : Nat) :
    Strip x (-↑m) ((w <<< m) ||| low y m) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,low,pack_bit]
  by_cases u : i<m
  · rw [decide_eq_true u,decide_eq_false (by omega),Bool.false_and,Bool.true_and,
        Bool.false_or,p _ (by omega)]
  rw [decide_eq_true (by omega),decide_eq_false u,Bool.true_and,Bool.false_and,
    Bool.or_false,← h,show -(m:Int)+i=0+↑(i-m:Nat) by omega]

private theorem first (a : Turn) (p : LeftEq x (a.cmd.load y)) (h : Strip x 0 w) :
    LeftEq (frame x 1) y ∧ Strip (frame x 1) 0 (advance a w) := by
  obtain ⟨u,v⟩ := readied a.safe p
  have e : a.cmd.turn x=frame x 1 := by
    funext i
    rw [Op.turn,a.ticks,a.width,frame]
    congr 1;omega
  rw [e] at v
  have g : low x 19=a.cmd.bits%2^19 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [low,pack_bit,Nat.testBit_mod_two_pow]
    by_cases k : i<19
    · rw [Present,a.width] at u
      rw [u _ k]
    rw [decide_eq_false k];rfl
  have b := append (y:=x) (fun _ _ => rfl) h 19
  rw [g] at b
  refine ⟨v,?_⟩
  intro i
  have f := Double.strip_after b 13 i
  rw [frame,show 0+(i:Int)-6*↑(1:Nat)= -↑(19:Nat)+↑(13:Nat)+↑i by omega]
  exact f

theorem folded (as : List Turn) (p : LeftEq x (load as)) (h : Strip x 0 w) :
    LeftEq (frame x as.length) stripe ∧ Strip (frame x as.length) 0 (fold as w) := by
  induction as generalizing x w with
  | nil => rw [List.length_nil,frame_zero];exact ⟨p,h⟩
  | cons a as ih =>
    obtain ⟨u,v⟩ := first a (y:=load as) p h
    rw [List.length_cons,Nat.add_comm,frame_add]
    exact ih u v

/-- Certificate for the single inverse scan. It characterizes the
patch uniquely, without relying on any particular inverse backend. -/
theorem exact (as : List Turn) (v : Nat) :
    Double.power (13*as.length) v=target as ↔ v=patch as := by
  let x : Row := fun j => if j<0 then load as j else false
  have h : Strip x 0 0 := by intro i;simp [x];omega
  have p : LeftEq x (load as) := fun _ e => if_pos e
  obtain ⟨a,b⟩ := folded as p h
  have q := append a b (53*as.length)
  have r : Strip x (-↑(72*as.length:Nat)) (patch as) := by
    simpa only [Nat.zero_shiftLeft,Nat.zero_or] using append p h (72*as.length)
  have s := Double.strip_after r (13*as.length)
  have t : Strip (run x (13*as.length)) (-↑(72*as.length:Nat)+↑(13*as.length:Nat))
      (target as) := by
    intro i
    have z := q i
    rw [frame,show -↑(53*as.length:Nat)+(i:Int)-6*↑as.length=
      -↑(72*as.length:Nat)+↑(13*as.length:Nat)+↑i by omega] at z
    exact z
  rw [← Double.strip_unique s t]
  exact ⟨fun e => Double.power_inj e,fun e => by rw [e]⟩

def expand : Pad.Letters → Nat → List Turn
  | [],d => List.replicate d clock
  | q::qs,d => command q :: (List.replicate 39 clock ++ expand qs d)

theorem length (qs : Pad.Letters) (d : Nat) : (expand qs d).length=Pad.width qs.length d := by
  induction qs with
  | nil => simp [expand,Pad.width]
  | cons q qs ih =>
    rw [expand,List.length_cons,List.length_append,List.length_replicate,ih,List.length_cons]
    unfold Pad.width;omega

theorem repeatClock (n : Nat) (as : List Turn) :
    load (List.replicate n clock ++ as)=Line.clock n (load as) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,load,ih,Line.clock];rfl

theorem tape (qs : Pad.Letters) (d : Nat) : load (expand qs d)=Pad.tape qs d := by
  induction qs with
  | nil => simpa only [List.append_nil] using repeatClock d []
  | cons q qs ih =>
    rw [expand,load,repeatClock,ih];rfl

theorem recurrent (qs : Pad.Letters) (d v : Nat) :
    Double.power (13*Pad.width qs.length d) v=target (expand qs d) ↔
      v=low (Pad.tape qs d) (72*Pad.width qs.length d) := by
  have e := exact (expand qs d) v
  rwa [patch,length,tape] at e

end Rule30.Two.Feedback.Compile
