import Rule30.GridRevisitPhaseDelayTouch
import Rule30.GridRevisitPhaseDelayRequest

/-!
The same pulse that drives lookup rewrites all earlier first
operands. Each write is a true physical inversion on the moving
pin, followed one tick later by two independent reads of the
changed cell at neighboring physical sites.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase.Unary (Program)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open Pair (Bits Initial Wave)

def baseRay (i : Nat) : Int := 16187+28470*↑i
def atPin (k i : Nat) := pin i+↑(waitFor (k-i))

variable {x : Row} {f g : Bits} {k i : Nat}

theorem slots (f g : Bits) (v : Program) (m : Nat) :
    Strip (row f g v) (16171+Pair.home m) 390 (Pair.cell (space f m) (space g m)) := by
  intro b l
  rw [row,Pair.Converter.install,if_neg (by unfold Pair.home;omega),
    if_neg (by unfold Pair.home;omega),
    show (16171:Int)+Pair.home m+↑b-(15423+748)=Pair.home m+↑b by omega]
  exact (Pair.installed _ _ _).2 m b l

theorem wave (h : Initial f g k) (v : Program) (j n : Nat) (l : j+n=73*k) :
    Wave (row f g v) (16171+Pair.home j) (Pair.mark n) := by
  have e := spaced h
  induction n generalizing j with
  | zero =>
    have w := slots f g v j
    have s : j=73*k := by omega
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e.1
    rw [s,a,b] at w
    rw [s]
    exact Pair.launch w
  | succ n ih =>
    have t := ih (j+1) (by omega)
    rw [Pair.stride,←Int.add_assoc] at t
    have w := (Pair.passive (e.2 j (by omega))).relay (slots _ _ _ _) t
    rw [show Pair.mark (n+1)=Pair.mark n+340 by unfold Pair.mark;omega]
    exact w

theorem active_pin (h : Initial f g k) (v : Program) (l : i<k) :
    Strip (frame (row f g v) (2+waitFor (k-i))) (baseRay i) 187 (Touch.written (f i) (g i)) := by
  have e := wave h v (73*i+1) (73*(k-i)-1) (by omega)
  rw [Pair.stride,←Int.add_assoc] at e
  have s := Touch.rewrite ((spaced h).2 (73*i) (by omega)) (slots _ _ _ _) e
  rw [show Pair.mark (73*(k-i)-1)+189=2+waitFor (k-i) by unfold Pair.mark waitFor;omega,
    show (16171:Int)+Pair.home (73*i)=baseRay i by unfold Pair.home baseRay;omega,
    space,space,if_pos (by omega),if_pos (by omega),show 73*i/73=i by omega] at s
  exact s

theorem neighborhood (h : Initial f g k) (v : Program) (l : i<k) :
    let x := run (board f g v) (waitFor (k-i))
    let j := atPin k i
    x (j-2)=true ∧ x (j-1)=false ∧ x j=(!f i) ∧ x (j+1)=false ∧ x (j+2)=true := by
  have y := active_pin h v l
  have a : ∀f g, (Touch.written f g).testBit 179=true ∧
      (Touch.written f g).testBit 180=false ∧ (Touch.written f g).testBit 182=false ∧
      (Touch.written f g).testBit 183=true := by decide +kernel
  have z (b : Nat) (u : b<187) :
      run (board f g v) (waitFor (k-i)) (atPin k i-181+↑b)=
        (Touch.written (f i) (g i)).testBit b := by
    have e := y b u
    rw [frame,show baseRay i+↑b+↑(2+waitFor (k-i):Nat)=atPin k i-181+↑b by
      unfold baseRay atPin pin;rw [Pair.location];omega,run_add] at e
    exact e
  obtain ⟨p,q,r,s⟩ := a (f i) (g i)
  dsimp only
  rw [show atPin k i-2=atPin k i-181+↑(179:Nat) by omega,
    show atPin k i-1=atPin k i-181+↑(180:Nat) by omega,
    show atPin k i+1=atPin k i-181+↑(182:Nat) by omega,
    show atPin k i+2=atPin k i-181+↑(183:Nat) by omega,
    z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide),p,q,r,s]
  have t := z 181 (by decide)
  rw [show atPin k i-181+↑(181:Nat)=atPin k i by omega,Touch.raw_value] at t
  exact ⟨rfl,rfl,t,rfl,rfl⟩

theorem split_bit {x : Row} {j : Int} {b : Bool} (a : x (j-2)=true) (c : x (j-1)=false)
    (d : x j=b) (e : x (j+1)=false) (f : x (j+2)=true) :
    step x (j-1)=(!b) ∧ step x j=b ∧ step x (j+1)=(!b) := by
  simp only [step,localRule,show j-1-1=j-2 by omega,show j-1+1=j by omega,
    show j+1-1=j by omega,show j+1+1=j+2 by omega,a,c,d,e,f]
  cases b <;> decide

theorem sweep (h : Initial f g k) (v : Program) (l : i<k) :
    let x := board f g v
    let t := waitFor (k-i)
    let j := atPin k i
    x (pin i)=f i ∧ run x t j=(!f i) ∧
    run x (t+1) (j-1)=f i ∧ run x (t+1) j=(!f i) ∧ run x (t+1) (j+1)=f i := by
  obtain ⟨a,b,c,d,e⟩ := neighborhood h v l
  have q := split_bit a b c d e
  rw [Bool.not_not] at q
  exact ⟨raw _ _ _ _,c,q⟩

theorem causal (h : Initial f g k) (v : Program) (l : i<k) (b : Bool) :
    let j := atPin k i
    let y := put (run (board f g v) (waitFor (k-i))) j b
    step y (j-1)=(!b) ∧ step y j=b ∧ step y (j+1)=(!b) := by
  obtain ⟨a,c,_,d,e⟩ := neighborhood h v l
  dsimp only
  apply split_bit
  · rw [put,if_neg (by omega),a]
  · rw [put,if_neg (by omega),c]
  · rw [put,if_pos rfl]
  · rw [put,if_neg (by omega),d]
  rw [put,if_neg (by omega),e]

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
