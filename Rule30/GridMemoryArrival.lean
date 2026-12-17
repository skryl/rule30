import Rule30.GridProductPipeline

/-!
Vary every other switch west of a distinguished input. The parity
of disagreements between two arbitrary inputs is a Pascal entry.
The unvaried digits between the switches may differ as well.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Wire.Head (differs)
open Ruler (frame)
open Transit.Integrals (cube pascal cube_xor cube_zero)

def site (m d r : Nat) : Int := -↑(beginTime m+d+2*r)

def output (m : Nat) (p : Data) (d r t : Nat) (w : Digits) :=
  !frame (install m p w) t (site m d r)

def integral (m : Nat) (p : Data) (d r t : Nat) :=
  cube d r (output m p d r t)

theorem step_difference (m : Nat) (p : Data) (d r t : Nat) (w : Digits) :
    let u := Transit.Integrals.flip w (d+2*r+1)
    (output m p d (r+1) (t+1) w ^^ output m p d (r+1) (t+1) u)=
      (output m p d (r+1) t w ^^ output m p d (r+1) t u ^^ output m p d r t w) := by
  have h := Wire.Beat.difference (Wire.Stream.tail m p (Product.varied w (d+2*r+1)))
  rw [show -↑(beginTime m+(d+2*r+1))=site m d (r+1)+1 by unfold site;omega] at h
  dsimp only [output]
  have a := Product.gap h t
  rw [show site m d (r+1)+2=site m d r by unfold site;omega] at a
  exact (show ∀ a b c d e : Bool,(a ^^ b)=(c ^^ d ^^ !e) →
    (!a ^^ !b)=(!c ^^ !d ^^ !e) by decide) _ _ _ _ _ a

theorem next (m : Nat) (p : Data) (d r t : Nat) (w : Digits) :
    integral m p d (r+1) (t+1) w=
      (integral m p d (r+1) t w ^^ integral m p d r t w) := by
  unfold integral
  rw [cube,cube,←cube_xor]
  apply congrArg (fun f => cube d r f w)
  funext z
  exact step_difference m p d r t z

theorem initial (m : Nat) (p : Data) (d r : Nat) (w : Digits) :
    integral m p d (r+1) 0 w=false := by
  unfold integral
  rw [cube,←cube_zero d r w]
  apply congrArg (fun f => cube d r f w)
  funext z
  rw [output,output,Ruler.origin,Ruler.origin,site,
    show beginTime m+d+2*(r+1)=beginTime m+(d+2*(r+1)) by omega,
    Product.literal,Product.literal,Transit.Integrals.flip,if_neg (by omega),Bool.xor_self]

theorem initial_difference (m : Nat) (p : Data) {d : Nat} {w v : Digits}
    (h : differs w v d) (t : Nat) :
    (integral m p d 0 t w ^^ integral m p d 0 t v)=true := by
  have z := Ruler.front (Wire.Beat.difference (Wire.Stream.tail m p h)) t
  unfold integral output site
  rw [cube,cube,show beginTime m+d+2*0=beginTime m+d by omega]
  exact (show ∀ a b : Bool,a≠b → (!a ^^ !b)=true by decide) _ _ z.1

theorem response (m : Nat) (p : Data) {d : Nat} {w v : Digits}
    (h : differs w v d) (r t : Nat) :
    (integral m p d r t w ^^ integral m p d r t v)=pascal r t := by
  induction t generalizing r with
  | zero =>
    cases r with
    | zero => exact initial_difference _ _ h 0
    | succ r => rw [initial,initial,Bool.xor_self,pascal]
  | succ t ih =>
    cases r with
    | zero => exact initial_difference _ _ h _
    | succ r =>
      rw [next,next,pascal,←ih (r+1),←ih r]
      exact (show ∀ a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=
        ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

end Rule30.Grid.Interleaved
