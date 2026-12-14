import Rule30.TwiceBounds

/-!
The two writes are on the original input ray. Both incoming borrows
are literal bits on nearby rays at tick 203. All dates in this
interface are independent of the input.
-/
namespace Rule30.Twice
open Packet Plan.Packed Stride Cert
open Diamond (Digits borrow)
open Diagonal.Packets.Ground (right)

variable {r : Row} {j : Int} {c : Bool} {d : Digits}

theorem window (h : Ready r j c d) :
    Has r (j-404) 408 (block (d 0) c) := by
  have a : Has r (j-404) 404 (code (d 0)) := h.tape 0
  exact a.append (m:=4) (b:=state c)
    (by rw [show j-404+↑(404:Nat)=j by omega];exact h.reg)

theorem guard (h : Ready r j c d) :
    Has r (j-808) 812 (wide (d 1) (d 0) c) := by
  have a : Has r (j-808) 404 (code (d 1)) := h.tape 1
  exact a.append (m:=408) (b:=block (d 0) c)
    (by rw [show j-808+↑(404:Nat)=j-404 by omega];exact window h)

theorem observed (u : Bool) (p : Digits) (k t i : Nat) (hi : i<130)
    (h : pass u (p k) (borrow p true k) t=true) :
    right (seed u p) (clock k+t) (addr k+(i:Int)-119) =
      (shot u (p k) (borrow p true k) t).testBit i := by
  have w := window (orbit u p k)
  simp only [Nat.zero_add] at w
  rw [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := sound w h.2 i hi
  rw [← run_add,show time u k+elapsed (route u (borrow p true k) t)=clock k+t by
      unfold time;have := h.1;omega] at e
  unfold right
  rw [e]
  congr 1
  have := h.1
  unfold index time addr
  omega

structure Write (r : Row) (t : Nat) (j : Int) (b x y : Bool) : Prop where
  old : right r (t+196) j=b
  preFirst : right r (t+203) j=(!(b ^^ x))
  first : right r (t+204) j=(b ^^ x)
  preSecond : right r (t+215) j=(!((b ^^ x) ^^ y))
  second : right r (t+216) j=((b ^^ x) ^^ y)

structure Bit (r : Row) (t : Nat) (j : Int) (b x y : Bool) : Prop
    extends Write r t j b x y where
  firstBorrow : right r (t+203) (j+2)=x
  secondBorrow : right r (t+203) (j+10)=y

theorem combined (u c b : Bool) :
    ((b ^^ early u c) ^^ late u c)=(b ^^ c) := by decide +revert

theorem high (u : Bool) (p : Digits) (k : Nat) :
    Bit (seed u p) (clock k) (addr k) (p k)
      (early u (borrow p true k)) (late u (borrow p true k)) := by
  obtain ⟨a,e⟩ := old u (p k) (borrow p true k)
  obtain ⟨b,h,l,f⟩ := controls u (p k) (borrow p true k)
  obtain ⟨q,g⟩ := first u (p k) (borrow p true k)
  obtain ⟨s,m⟩ := before u (p k) (borrow p true k)
  obtain ⟨v,n⟩ := second u (p k) (borrow p true k)
  have z : addr k+↑(119:Nat)-119=addr k := by omega
  have x : addr k+↑(121:Nat)-119=addr k+2 := by omega
  have y : addr k+↑(129:Nat)-119=addr k+10 := by omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [← z,observed _ _ _ _ _ (by decide) a,e]
  · rw [← z,observed _ _ _ _ _ (by decide) b,f]
  · rw [← z,observed _ _ _ _ _ (by decide) q,g]
  · rw [← z,observed _ _ _ _ _ (by decide) s,m,combined]
  · rw [← z,observed _ _ _ _ _ (by decide) v,n,combined]
  · rw [← x,observed _ _ _ _ _ (by decide) b,h]
  · rw [← y,observed _ _ _ _ _ (by decide) b,l]

end Rule30.Twice
