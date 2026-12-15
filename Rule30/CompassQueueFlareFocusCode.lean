import Rule30.CompassQueueFlareFocusTest
import Rule30.CompassQueueFlareLoad

/-! A uniform finite patch for every input. Width depends only
on the processed prefix and the remaining length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock)
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

variable (q : Clock) (p : Program) (r : Int)

def origin := q.d≤r ∧ ∀ i≥r,q.x i=false

theorem blank (b : origin q r) (t : Nat) (i : Int) (l : r≤i) :
    frame q.x t i=false := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,b.2 _ l]
  | succ t ih =>
    have f := ih i l
    have g := ih (i+1) (by omega)
    have h := ih (i+2) (by omega)
    rw [frame,run,Rule30.step]
    unfold frame at f g h
    rw [show i+↑(t+1:Nat)-1=i+↑t by omega,show i+↑(t+1:Nat)=i+1+↑t by omega,
      show i+1+↑t+1=i+2+↑t by omega,f,g,h]
    rfl

def stop (u : Word) (l : Nat) := r-q.tap (address u+1)+pos q (duration p u l)
def width (u : Word) (l : Nat) := (stop q p r u l-site 0).toNat

theorem upper (b : origin q r) (u w : Word) (i : Int) (l : stop q p r u w.length≤i) :
    test q p u w i=false := by
  let e := launch 0 (u++w)
  let n := duration p u w.length
  let j := address u
  have a : pos (age q e) n≤i := by
    have s : q.tap (address u+1)≤q.d := by unfold Clock.tap;omega
    change pos q (duration p u w.length)≤i
    unfold stop at l
    have := b.1
    omega
  change board (age q e) n j i=false
  rw [before _ _ _ _ a,shift,location]
  apply blank q r b
  change r≤i+(q.tap (address u+1)-pos q (duration p u w.length))
  unfold stop at l
  omega

def code (f : Word → Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data v :=
    let u := v.take (f v)
    let w := v.drop (f v)
    List.ofFn fun i : Fin (width q p r u w.length) => test q p u w (site 0+↑i.val)

theorem encoded (b : origin q r) (f : Word → Nat) (v : Word) :
    (code q p r f).row v=test q p (v.take (f v)) (v.drop (f v)) := by
  let u := v.take (f v)
  let w := v.drop (f v)
  rw [show test q p (v.take (f v)) (v.drop (f v))=test q p u w from rfl]
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have g : Base (test q p u w) (site 0) 47 :=
      base (age q (launch 0 (u++w))) (duration p u w.length) (address u)
    rw [g _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [upper q p r b u w i (by unfold width at h;unfold u w;omega)]
  simp [Watched.code,Period.read]

theorem compiled (b : origin q r) (f : Word → Nat) (u w : Word)
    (h : f (u++w)=u.length) :
    (code q p r f).row (u++w)=test q p u w := by
  rw [encoded q p r b,h,List.take_left,List.drop_left]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
