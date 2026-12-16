import Rule30.QueueDialFlintStamp

/-! A single upstream intervention reverses the downstream verdict. The receiver never reads the sender. The entire western continuation is unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def pairAt (x : Row) (j : Int) (a : Bool) (i : Fin 12) (c : Nat) :=
  ∀u≤91,frame x u j=(wheel (c+u) i ^^ a) ∧ frame x u (j+1)=wheel (c+u) (i+1)

def westRay (x : Row) (j : Int) (t : Nat) := frame x t (j-1)
def received (x : Row) (j : Int) := heard (westRay x j) 0

variable (x : Row) (j : Int) (a : Bool) (i : Fin 12) (c : Nat)
  (h : pairAt x j a i c)

include h in
theorem send (u : Nat) (l : u≤91) :
    westRay x j u=wire a i (x (j-1) ^^ trail a i c) (c+u) := by
  induction u with
  | zero => rw [westRay,Ruler.origin,Nat.add_zero,wire,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | succ u ih =>
    rw [←Nat.add_assoc c u 1,advance,←ih (by omega),westRay,westRay,Ruler.add]
    conv => lhs; rw [frame,run,run,Rule30.step,Int.natCast_one,
      show j-1+1-1=j-1 by omega,show j-1+1=j by omega]
    rw [(h u (by omega)).1,(h u (by omega)).2]

include h in
theorem transmitted : received x j ↔ a=true := by
  let v := fun t => westRay x j (t-c)
  have f : heard v c ↔ a=true := by
    apply decode a i (x (j-1) ^^ trail a i c)
    intro t lo hi
    rw [show v t=westRay x j (t-c) from rfl,send x j a i c h _ (by omega),Nat.add_sub_of_le lo]
  have g (u : Nat) : printAt v (c+u)=printAt (westRay x j) u := by
    simp only [printAt,ink,v, Nat.add_assoc c, Nat.add_sub_cancel_left]
  apply Iff.trans _ f
  constructor
  · rintro ⟨t,_,r,b⟩
    exact ⟨c+t,by omega,by omega,(g t).trans b⟩
  rintro ⟨t,l,r,b⟩
  exact ⟨t-c,by omega,by omega,(g (t-c)).symm.trans (by rw [Nat.add_sub_of_le l];exact b)⟩

include h in
theorem other : pairAt (Flare.Copy.flip x j) j (!a) i c := by
  intro u l
  have f : Rightmost (Flare.Copy.flip x j) x j := by
    refine ⟨by simp [Flare.Copy.flip],?_⟩
    intro z hz;rw [Flare.Copy.flip,if_neg (by omega)]
  have g := Ruler.front f u
  refine ⟨?_,(g.2 (j+1) (by omega)).trans (h u l).2⟩
  have m := g.1
  rw [(h u l).1] at m
  cases h₁ : frame (Flare.Copy.flip x j) u j <;> cases h₂ : wheel (c+u) i <;>
    cases a <;> simp_all

include h in
theorem verdict :
    (received x j ↔ a=true) ∧ (received (Flare.Copy.flip x j) j ↔ a=false) := by
  refine ⟨transmitted x j a i c h,?_⟩
  rw [transmitted _ _ _ _ _ (other x j a i c h),Bool.not_eq_true']

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
