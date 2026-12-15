import Rule30.CompassBellApertureSevenTwistMix

/-!
A fixed clock packet. Each command occupies the same width in the
launch frame and always takes 280 steps. Neither progress nor the
next launch location depends on the command or either front state.
-/
namespace Rule30.Watched.Control.Seven.Edge.Twist
open Torch (Outside pull mix)

def remaining (r : Nat) (cs : List Command) := r+5*cs.length
def cost (cs : List Command) := 280*cs.length
def lower (r : Nat) (cs : List Command) : Int := 15*r-18*cost cs

def packet (r : Nat) : List Command → Row
  | [] => wall 0
  | g::cs =>
    let j := remaining r cs
    command g j (pull 280 (endSite j) (packet r cs))

variable {r : Nat} {cs : List Command} {g : Command} {b : Bool} {s : Row}

theorem space : remaining r (g::cs)=remaining r cs+5 := by unfold remaining;simp;omega
theorem span : cost (g::cs)=280+cost cs := by unfold cost;simp;omega
theorem less : lower r (g::cs)=lower r cs-18*280 := by rw [lower,lower,span];omega

theorem regular {x : Row} {d : Nat} {m l : Int} (h : Outside x 0 l m) (p : d%7=0) :
    Outside x d l m := by
  have a : wall d=wall 0 := by funext i;rw [wall,wall,p]
  exact ⟨by rw [a];exact h.lower,by rw [a];exact h.upper⟩

theorem finite (r : Nat) (cs : List Command) :
    Outside (packet r cs) 0 (lower r cs) (endSite (remaining r cs)) := by
  induction cs with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons g cs ih =>
    have a := (regular (d:=280) ih (by decide)).back.2 0 (Nat.zero_le _)
    rw [run] at a
    rw [packet,space,less]
    constructor
    · intro i l
      have e : i<offset (remaining r cs) := by unfold offset endSite remaining;unfold lower at l;omega
      rw [command,if_neg (by omega)]
      exact a.lower _ (by omega)
    intro i u
    have e : offset (remaining r cs)+30≤i := by unfold offset endSite at *;omega
    rw [command,if_neg (by omega)]
    exact a.upper _ (by unfold endSite at *;omega)

theorem commute (g : Command) (r : Nat) (x y : Row) :
    mix 0 x (command g r y)=mix 0 (command g r x) y := by
  funext i
  rw [mix,mix,command,command]
  split
  · simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  rfl

def combined (r : Nat) (cs : List Command) (s : Row) := mix 0 s (packet r cs)

def Trace (r : Nat) : List Command → Bool → Row → Prop
  | [],b,s => s (endSite r+3)=b
  | g::cs,b,s =>
    let j := remaining r cs
    s (offset j+21)=g.1 ∧ s (offset j+27)=g.2 ∧ s (endSite (j+5)+3)=b ∧
      Trace r cs (next g b) (run s 280)

def final : List Command → Bool → Bool
  | [],b => b
  | g::cs,b => final cs (next g b)

set_option maxRecDepth 10000

theorem transmit (h : Front s (remaining r cs) b) (u : 1≤lower r cs) :
    let x := combined r cs s
    Trace r cs b x ∧ (∀ i<cost cs,¬alarm.fires (run x i)) ∧
    Front (run x (cost cs)) r (final cs b) := by
  induction cs generalizing s b with
  | nil =>
    have e : combined r [] s=s := by funext i;exact Torch.base rfl
    dsimp only [cost,Trace,final,List.length_nil,Nat.mul_zero]
    rw [e]
    exact ⟨h.face,by intro i a;omega,h⟩
  | cons g cs ih =>
    rw [space] at h
    rw [less] at u
    let j := remaining r cs
    have a : Lane (command g j s) 280 (endSite j) := h.during g
    have v := regular (d:=280) (finite r cs) (by decide)
    have w : 1≤endSite j := by unfold endSite j remaining;unfold lower at u;omega
    obtain ⟨k,l,p⟩ := ih (h.nextSlot g) (by omega)
    have f : ∀ i : Int,endSite j<i →
        mix 0 (command g j s) (pull 280 (endSite j) (packet r cs)) i=command g j s i := by
      intro i e
      have t := (v.back.2 0 (by decide)).upper i (by unfold j at e;omega)
      rw [run] at t
      exact Torch.base t
    obtain ⟨m,n,o⟩ := commandBits g h
    dsimp only [Trace,final,combined,packet]
    rw [commute,span,run_add,arrival a v (by decide)]
    refine ⟨⟨?_,?_,?_,k⟩,?_,p⟩
    · rw [f _ (by unfold offset endSite j;omega),m]
    · rw [f _ (by unfold offset endSite j;omega),n]
    · rw [f _ (by unfold endSite j;omega),o]
    intro i t
    by_cases e : i<280
    · exact avoid a v (by omega) w i e
    rw [show i=280+(i-280) by omega,run_add,arrival a v (by decide)]
    exact l _ (by omega)

end Rule30.Watched.Control.Seven.Edge.Twist
