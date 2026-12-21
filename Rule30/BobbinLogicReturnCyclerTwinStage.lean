import Rule30.BobbinLogicReturnCyclerTwinPorts

/-!
The initial words on the two sides of the middle control are independent
unbounded inputs. Each transition reads the low digit of one side and
updates its quotient by an affine map. The next transition reads the
opposite side. Additions are specified by their future phase action.
They need not appear as adjacent literal units.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Five (Writes store)
open Action (act below)
open Branch (Same)
open Reel (ticks)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000

def layout (left : Bool) (c d : Tape) (n y : Nat) :=
  if left then store n ++ c ++ ticks 2 y ++ d
  else ticks 2 y ++ c ++ store n ++ d

def midTarget (left : Bool) (o : Op) (c : Tape) :=
  if left then ticks 2 o.add ++ c else c

def lastTarget (left : Bool) (o : Op) (d : Tape) :=
  if left then d else ticks 2 o.add ++ d

theorem join {n : Nat} {w s t v u r z : Tape} (e : Writes n w s t v)
    (b : Writes n u t r z) : Writes n (w++u) s r (v++z) := by
  refine ⟨by rw [Action.append,e.1,b.1],?_⟩
  rw [Action.below.product,e.1]
  exact (Branch.sameValid n).both e.2 b.2

theorem exactWrite (n : Nat) {s w t v : Tape} (g : Sends s w t v) :
    Writes n w s t v :=
  ⟨g.1,by rw [g.2]; exact fun _ _=>rfl⟩

theorem stage {h : Nat} {left : Bool} {o : Op} {r : Digit} {c d u v : Tape}
    (hc : Writes h c (middleIn left r o) (middleOut left r o) (midTarget left o u))
    (hd : Writes h d (lastIn left r o) (close left r o) (lastTarget left o v))
    (e : Legal r) (x y : Nat) :
    Writes h (layout left c d (25*x+r.val) y) (enter left r o) (close left r o)
      (layout (!left) u v y (value o x)) := by
  cases left <;>
    simp only [middleIn,middleOut,lastIn,enter,layout,midTarget,lastTarget,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] at hc hd ⊢
  · have g := join (join (join (exactWrite h (load true o e y)) hc)
      (exactWrite h (calculate o r x))) hd
    simpa only [value,Reel.ticks_add,List.append_assoc] using g
  · have g := join (join (join (exactWrite h (calculate o r x)) hc)
      (exactWrite h (load false o e y))) hd
    simpa only [value,Reel.ticks_add,List.append_assoc] using g

variable {σ : Type} (code : σ → Digit → Op) (f : σ → Digit → σ)

def Plays : Nat → σ → Bool → Nat → Nat → Tape → Prop
  | 0,_,_,_,_,_ => True
  | k+1,s,left,n,y,w => ∀r x, Legal r → n=25*x+r.val →
      act w (enter left r (code s r))=close left r (code s r) ∧
      Plays k (f s r) (!left) y (value (code s r) x) (below w (enter left r (code s r)))

theorem prepare (k : Nat) (s : σ) (left : Bool) :
    ∃ b c d, ∀ n y w, Same b w (layout left c d n y) → Plays code f k s left n y w := by
  induction k generalizing s left with
  | zero => exact ⟨0,[],[], fun _ _ _ _=>True.intro⟩
  | succ k ih =>
    let b r := Classical.choose (ih (f s r) (!left))
    have h r := Classical.choose_spec (ih (f s r) (!left))
    let u r := Classical.choose (h r)
    have j r := Classical.choose_spec (h r)
    let v r := Classical.choose (j r)
    have child r := Classical.choose_spec (j r)
    obtain ⟨c,hc⟩ := middle left (code s) b (fun r => midTarget left (code s r) (u r))
    obtain ⟨d,hd⟩ := rear left (code s) b (fun r => lastTarget left (code s r) (v r))
    obtain ⟨m,l⟩ := Uniform.Reach.common (fun r => (enter left r (code s r)).length+b r)
    refine ⟨m,c,d,fun n y w same => ?_⟩
    rw [Plays]
    intro r x e a
    subst n
    have g := (stage (hc r) (hd r) e x y).transfer same (l r)
    exact ⟨g.1,child r _ _ _ g.2⟩

theorem existsControl (k : Nat) (s : σ) (left : Bool) :
    ∃ c d, ∀ n y, Plays code f k s left n y (layout left c d n y) := by
  obtain ⟨_,c,d,h⟩ := prepare code f k s left
  exact ⟨c,d,fun n y => h n y _ (fun _ _ => rfl)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
