import Rule30.ForwardLoomSieveLink
import Rule30.ForwardLoomSieveRead

/-! A uniform finite patch, even allowing separate readers a fixed
bound for each length. Only the raw tape and lengths enter the code. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass (bit)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header
open Focus.Path (seed)

def order (d : Nat) := (2*width d)*(2*width d)
def room : Int := ↑(header program).length+2
def lastTick (d : Nat) := Gate.date (order d) ((seed program).P*rank d)
def span (d : Nat) :=
  (room-(basis d).tap (address d+1)+Gate.pin (order d)+9470+7*↑(lastTick d)).toNat

def compile (w : Bits) :=
  let d := depth w
  physical d (oneField d w) (otherField d w) (flag w)

def fixed (f : Bits → Row) (sizes : Bits → Nat) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun i : Fin (sizes w) => f w i.val

def code := fixed compile (fun w => span (depth w))

private theorem stable {q : Clock} (h : Focus.origin q room) (t : Nat) :
    Focus.origin (Focus.age q t) room :=
  ⟨h.1,fun i l => Focus.blank q room h (q.P*t) i l⟩

theorem space (d : Nat) (u v : Bits) (b : Bool) :
    Focus.origin (plan d u v b).q room :=
  stable (stable (Focus.room (header program)) (shift d)) _

theorem drift (d : Nat) (u v : Bits) (b : Bool) :
    (plan d u v b).drift=(basis d).tap (address d+1)-(point d u v-↑(time d u v)) := by
  have f : (plan d u v b).q.tap (plan d u v b).k=(basis d).tap (address d+1) :=
    Focus.location _ _ _
  rw [Gate.Layout.drift,f]
  rfl

variable {d : Nat} {u v : Bits}

theorem count (h : Fits d u v) : (Mirror.masks u v).length=order d := by
  rw [(Mirror.two u v (h.1.trans h.2.symm)).1,h.1,order]

theorem bound_time (h : Fits d u v) : date d u v≤lastTick d := by
  rw [date,count h,lastTick,Gate.date,Gate.date]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

theorem rightmost (h : Fits d u v) (b : Bool) (i : Int) (l : ↑(span d)≤i) :
    physical d u v b i=false := by
  apply (plan d u v b).blank room (space d u v b)
  rw [drift,point,Gate.cell]
  have z := Elm.range (date d u v)
  have r := bound_time h
  unfold date at z r
  unfold span at l
  rw [count h] at z r ⊢
  omega

theorem exterior (d : Nat) (u v : Bits) (b : Bool) (i : Int) (l : i<0) :
    physical d u v b i=Oak.left.read (0-i-1).toNat := by
  rw [Oak.left_read]
  exact ((plan d u v b).left i l).trans (bit.same (by omega))

theorem prepared (h : Fits d u v) (b : Bool) :
    compile (raw d u v b)=physical d u v b := by
  dsimp only [compile]
  rw [recovered h,(masks h b).1,(masks h b).2,flagAt]

theorem geometry (h : Fits d u v) (b : Bool) :
    (code.data (raw d u v b)).length=span d := by
  simp only [code,fixed,List.length_ofFn,recovered h]

private theorem pack (f : Bits → Row) (sizes : Bits → Nat) (w : Bits) (n : Nat) (x : Row) (e : sizes w=n)
    (p : f w=x)
    (a : ∀ i<0,x i=Oak.left.read (0-i-1).toNat)
    (r : ∀ i : Int,↑n≤i → x i=false) : (fixed f sizes).row w=x := by
  funext i
  rw [Encoding.row]
  simp only [fixed,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,e,p]
  split
  · exact (a _ (by assumption)).symm
  split
  · rw [show (↑(i-0).toNat:Int)=i by omega]
  rw [r _ (by omega)]
  simp [Period.read]

theorem installed (h : Fits d u v) (b : Bool) :
    code.row (raw d u v b)=physical d u v b :=
  pack compile (fun w => span (depth w)) _ _ _ (congrArg span (recovered h b)) (prepared h b) (exterior d u v b) (rightmost h b)

end Rule30.ForwardLoom.Sieve
