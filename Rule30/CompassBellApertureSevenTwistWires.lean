import Rule30.CompassBellApertureSevenTwistRead

namespace Rule30.Watched.Control.Seven.Edge.Twist
open FeedRail

def size (m : Nat) := 6*(56+280*m+duration (rest m)+7)
def bits (cs : List Command) := cs.flatMap (fun g => [g.1,g.2])
def decode : List Bool → List Command
  | a::b::xs => (a,b)::decode xs
  | _ => []

def install (m : Nat) (g : Command) :=
  shell (blocks m) (size m) (fun w => initial (decode w) g)
def source (cs : List Command) (g : Command) :=
  Anchor.begin (initial cs g) (size cs.length) (blocks cs.length+4)

theorem decoded (cs : List Command) : decode (bits cs)=cs := by
  induction cs with
  | nil => rfl
  | cons g cs ih => exact congrArg (List.cons g) ih

theorem split (cs : List Command) (g : Command) :
    (∀ i : Int,i≤0 → initial cs g i=controller cs.length g (-i).toNat) ∧
     (∀ i : Int,0<i → initial cs g i=stream cs i) :=
  ⟨fun _ h => if_pos h,fun _ h => if_neg (by omega)⟩

theorem tail (n d : Nat) (g : Command) : Tail (delayRail (reader g) d n) (n+7) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [sizeOfPulses] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+7=n+7+1 by omega]
    exact (ih _).grow _

theorem leftEnd (cs : List Command) (g : Command) (j : Nat) :
    initial cs g (-↑(j+size cs.length:Nat))=alternating j := by
  rw [(split cs g).1 _ (by omega),show (- -↑(j+size cs.length:Nat):Int).toNat=j+size cs.length by omega]
  exact tail (startTime cs) 0 g j

theorem exterior (cs : List Command) (g : Command)
    (i : Int) (u : 15*blocks cs.length+53<i) : initial cs g i=wall 0 i := by
  have v := regular (d:=56) (finite (rest cs.length) cs) (by decide)
  rw [show remaining (rest cs.length) cs=blocks cs.length by rfl] at v
  have h := (v.back.2 0 (by decide)).upper i (by unfold endSite;omega)
  rw [run] at h
  rw [(split cs g).2 _ (by omega),stream,Torch.base h,front,shift,Torch.head,if_neg (by omega),
    wall,wall,show (i-↑(15*(blocks cs.length+1):Nat))%15=i%15 by omega]

theorem supported (cs : List Command) (g : Command) :
    Anchor.Support (initial cs g) (size cs.length) (blocks cs.length+4) := by
  constructor
  · unfold size;omega
  · intro i
    rw [FeedRail.shift,show (-↑i-↑(size cs.length):Int)= -↑(i+size cs.length:Nat) by omega]
    exact leftEnd cs g i
  intro i l;exact exterior cs g i (by omega)

theorem wired (cs : List Command) (g : Command) :
    (install cs.length g).row (bits cs)=initial cs g := by
  have e := shell_eq (blocks cs.length) (size cs.length) (fun w => initial (decode w) g)
    (bits cs) (by simp only [decoded];exact leftEnd cs g)
    (by simp only [decoded];intro i l;exact exterior cs g i (by unfold literalB at l;omega))
  simp only [decoded] at e
  exact e

theorem copy {r : Nat} {cs : List Command} {b : Bool} {x y : Row} (a : Trace r cs b x)
    (h : ∀ d≤cost cs,∀ i : Int,0<i → run y d i=run x d i) : Trace r cs b y := by
  induction cs generalizing b x y with
  | nil => exact (h 0 (Nat.zero_le _) _ (by unfold endSite;omega)).trans a
  | cons g cs ih =>
    obtain ⟨w,v,t,f⟩ := a
    refine ⟨(h 0 (Nat.zero_le _) _ (by unfold offset endSite;omega)).trans w,
      (h 0 (Nat.zero_le _) _ (by unfold offset endSite;omega)).trans v,
      (h 0 (Nat.zero_le _) _ (by unfold endSite;omega)).trans t,ih f ?_⟩
    intro d u i p
    rw [←run_add,←run_add]
    exact h _ (by rw [span];omega) _ p

theorem quiet (cs : List Command) (g : Command) :
    ∀ i<startTime cs,¬alarm.fires (run (initial cs g) i) :=
  (prelude (reader g) (d:=0) (startup cs).1 (read cs).1).silent

theorem installed (cs : List Command) (g : Command) :
    Trace (rest cs.length) cs false (run (initial cs g) 56) := by
  apply copy (startup cs).2.1
  intro d w i l
  rw [←run_add,←run_add]
  have a : 56+d≤startTime cs := by unfold startTime complete;omega
  let y := delayRail (reader g) (0+(56+d)) (startTime cs-(56+d))
  have h := prelude y (d:=0) (n:=56+d) (startup cs).1
    (fun j t => (read cs).1 j (by omega))
  have z : initial cs g=paste (delayRail y 0 (56+d)) (stream cs) := by
    unfold initial controller y
    rw [←Duet.Loop.delay_add,Nat.add_sub_of_le a]
    rfl
  rw [z,h.eq,paste,if_neg (by omega)]

end Rule30.Watched.Control.Seven.Edge.Twist
