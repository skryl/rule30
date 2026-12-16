import Rule30.DoubleRelayBobbinTrackSoloFenceKnockPulse

/-! Build all 2k control bits using the moving histories strictly before
launch. The answer does not occur among the compiler arguments. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Wire (choose trial attach pins Past)
variable {u k : Nat} {x : Row} {p : Past u k}

def compiler (u k : Nat) (p : Past u k) :=
  fill (trial u k p) (u+1) (target u k) (fun _=>false) (2*k)

theorem convert (a : pins u k x=p) (y : Row) (n : Nat) (b : n≤2*k) (z : 0<k) :
    fill (choose u k) (u+1) (target u k) (attach u x y) n=
      attach u x (fill (trial u k p) (u+1) (target u k) y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill,fill,ih (by omega)]
    have q (w : Row) : choose u k (attach u x w) (u+1+n) =
        trial u k p w (u+1+n) :=
      Wire.agrees ((Wire.attach_pins u k x w).trans a) (fun _ v => if_pos v)
        (by omega) (by omega) z
    rw [put,put,q]
    split
    · rfl
    funext i
    by_cases l : i<11-(u:Int)
    · simp [attach,Queue.Flare.Copy.flip,l]
    simp [attach,Queue.Flare.Copy.flip,l,show i≠11-(↑u+1+↑n) by omega]

theorem reconstructed (x : Row) (u k : Nat) (z : 0<k)
    (q : ∀d,u<d → d≤u+2*k → choose u k x d=target u k d) :
    Keep x (attach u x (compiler u k (pins u k x))) (u+2*k+1) := by
  let y := attach u x (compiler u k (pins u k x))
  have f := filled (Wire.port u k z) (u+1) (target u k) (attach u x (fun _=>false)) (2*k)
  rw [convert (p:=pins u k x) rfl _ _ (Nat.le_refl _) z] at f
  have h (n : Nat) (l : u<n) (r : n≤u+2*k+1) : Keep x y n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : u<n
      · have prior := ih e (by omega)
        intro i g
        by_cases b : 11-↑n<i
        · exact prior i b
        rw [show i=11-↑n by omega]
        exact Classical.byContradiction fun no => (Wire.port u k z).diff
          (x:=x) (y:=y) (d:=n) ⟨no,prior⟩
          ((q n e (by omega)).trans (f.2 n e (by omega)).symm)
      intro i g
      exact (if_neg (by omega : ¬i<11-↑u)).symm
  exact h _ (by omega) (Nat.le_refl _)

theorem hardware (s : Job) (n d : Nat) (l : (stage s n).depth<d) (r : d≤visit s n) :
    let u := (stage s n).depth
    let k := hops s n
    row s (11-↑d)=compiler u k (pins u k (row s)) (11-↑d) := by
  let p := stage s n
  have g : visit s n=p.depth+2*hops s n := Pair.release p
  have b : 0<hops s n := Nat.lt_trans (by decide) (Pair.spacious p).1
  have a := reconstructed (row s) p.depth (hops s n) b
    (fun i h hi => (window s n).atDepth h (by change i≤visit s n;omega))
  dsimp only
  rw [a _ (by omega),attach,if_pos (show 11-↑d<(11:Int)-↑p.depth by unfold p;omega)]

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
