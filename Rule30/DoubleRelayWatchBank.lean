import Rule30.DoubleRelayWatchSource

/-!
The X bank occupies 22 rays per digit. Its readout uses only those
rays and the adjacent two head cells. A phase correction bounded
in terms of width alone works for every execution time, even on
an infinite nonhalting run.
-/
namespace Rule30.Two.Feedback.Five.Watch

def band (w : Nat) : Int := -22*(w:Int)
def period (w : Nat) := let k := 11*w+1; 2^(k.log2+1+k)
def crop (x : Row) (w : Nat) : Row := fun j => if band w≤j ∧ j≤1 then x j else false
def view (x : Row) (w t : Nat) := Ruler.frame (crop x w) (t%period w)
def phase (w t : Nat) := period w-t%period w

theorem lower (w : Nat) : 0<period w := Nat.two_pow_pos _

theorem localRead {x y : Row} (w : Nat) (p : ∀ j≥band w, x j=y j) :
    OutPort.opening x w=OutPort.opening y w := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    have e : OutPort.opened x=OutPort.opened y := by
      rw [OutPort.opened,OutPort.opened,p _ (by unfold band;omega),p (-13) (by unfold band;omega)]
    rw [OutPort.opening,OutPort.opening,e]
    congr 2
    apply ih
    intro i hi
    exact light_cone (fun j lo _ => p j (by unfold band at *;omega))

theorem periods {x : Row} (h : ∀ j≥2,x j=false) (w t n : Nat) (j : Int) (e : band w≤j) :
    Ruler.frame x (t+period w*n) j=Ruler.frame x t j := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (RayPeriod.blank h (11*w+1) _ Nat.lt_log2_self _ j (by unfold band at e;omega)).trans ih

theorem viewAt {x : Row} (h : ∀ j≥2,x j=false) (w t : Nat) (j : Int) (e : band w≤j) :
    view x w t j=Ruler.frame x t j := by
  have g : ∀ i≥band w, crop x w i=x i := by
    intro i hi
    rw [crop]
    split
    · rfl
    rw [h _ (by omega)]
  have f := periods h w (t%period w) (t/period w) j e
  rw [Nat.mod_add_div] at f
  exact (Ruler.same g _ j e).trans f.symm

theorem block {x y : Row} {w : Nat} (p : ∀ j, band w≤j → j≤1 → x j=y j) (t : Nat) :
    view x w t=view y w t := by
  have e : crop x w=crop y w := by
    funext j
    unfold crop
    split
    · rename_i hp; exact p _ hp.1 hp.2
    rfl
  rw [view,view,e]

namespace Layout
variable (c : Layout) (a : Nat) (q : Bool) (n t : Nat)

theorem blankRaw (j : Int) (e : 2≤j) : c.raw a q n j=false := by
  rw [c.upper a q n _ (by omega),tail _ _ _ j e]

theorem blankLater (j : Int) (e : 2≤j) : Ruler.frame (c.packet a q) t j=false := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,c.tail _ _ _ e]
  | succ t ih =>
    rw [Ruler.add]
    change localRule (Ruler.frame _ _ (j+1-1)) (Ruler.frame _ _ (j+1))
      (Ruler.frame _ _ (j+1+1))=_
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem waiting (j : Int) (hj : band c.width≤j) :
    view (c.raw a q n) c.width (c.ticks n) j=c.packet a q j := by
  rw [viewAt (c.blankRaw a q n) _ _ _ hj,c.restore]

theorem past (j : Int) (hj : band c.width≤j) :
    view (Ruler.frame (c.packet a q) t) c.width (phase c.width t) j=c.packet a q j := by
  rw [viewAt (c.blankLater a q t) _ _ _ hj,← Ruler.add]
  have g := Nat.mod_add_div t (period c.width)
  have p := Nat.mod_lt t (lower c.width)
  have r := periods (c.tail a q) c.width 0 (t/period c.width+1) j hj
  rw [Nat.mul_succ,Nat.zero_add,Ruler.origin] at r
  rw [show t+phase c.width t=period c.width*(t/period c.width)+period c.width by
    unfold phase;omega]
  exact r

theorem parked (e : period c.width ∣ c.beat) (j : Int) (hj : band c.width≤j) :
    c.raw a q n j=c.packet a q j := by
  have g : period c.width ∣ c.ticks n := by rw [mul];exact Nat.dvd_trans e (Nat.dvd_mul_right _ _)
  have v := c.waiting a q n j hj
  rw [view,Nat.mod_eq_zero_of_dvd g,Ruler.origin,crop] at v
  split at v
  · exact v
  rw [c.blankRaw a q n _ (by omega),c.tail a q _ (by omega)]

theorem canonical (e : period c.width ∣ c.beat) (h : a<2^c.width) :
    OutPort.opening (c.raw a q n) c.width=a :=
  (localRead _ (c.parked a q n e)).trans (OutPort.subtract (c.armed a q) h).1

def aligned (w m : Nat) : Layout := ⟨period w-1,w,m⟩

theorem alignedBeat (w m : Nat) : (aligned w m).beat=period w := by
  have p := lower w
  unfold beat aligned
  simp only
  omega

theorem alignedRead (w m : Nat) (h : a<2^w) :
    OutPort.opening ((aligned w m).raw a q n) w=a := by
  apply (aligned w m).canonical a q n _ h
  rw [alignedBeat]
  exact Nat.dvd_refl _

end Layout
end Rule30.Two.Feedback.Five.Watch
