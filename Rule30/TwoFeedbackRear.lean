import Rule30.TwoFeedbackCrossChoice

/-!
Each of the four live packets extends to two 439-cell packets.
The extra bit is visible at offset 403. Neither its position nor
its polarity depends on the first two bits.
-/
namespace Rule30.Two.Feedback.Control.Rear
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op Stride

def packet (l : Level) (b : Bool) : Nat := [
  0x5a830651480fec17d800fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6,
  0x4c00a2b669635b7346c88e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
  0x19ab42f90f1719c4f3a82ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
  0x4021d6117ce2e57e8f409ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6,
  0x320a1881723f236afc00fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6,
  0x3f6b5ac814ea82568088e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
  0x171d8d3d936b7ecc76482ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
  0x4976a7e1e20272202bc09ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6][l.val+if b then 0 else 4]!

structure Port (x y : Row) (l : Level) (b : Bool) : Prop where
  base : LeftEq x y
  data : Has x 0 439 (packet l b)

variable {x y : Row} {l : Level} {b : Bool}

theorem Port.head (a : Port x y l b) : At x y (phase l) := by
  have e : ∀ (i : Level) (j : Bool), agree 102 (packet i j) (word (phase i))=true :=
    by decide +kernel
  exact ⟨a.base,a.data.replace (by decide) (e l b)⟩

theorem Port.read (a : Port x y l b) : x 40=low l ∧ x 77=high l ∧ x 403=b := by
  have h := Holds.read (w:=[]) (y:=y) a.head
  have p : ∀ (i : Level) (j : Bool), (packet i j).testBit 403=j := by decide +kernel
  exact ⟨h.1,h.2.1,(a.data 403 (by decide)).symm.trans (p l b)⟩

theorem Port.apart {r s : Row} (a : Port x y l true) (c : Port r s l false) :
    (∀ i : Nat, i<365 → x i=r i) ∧ x 403≠r 403 := by
  have p : ∀ i : Level, agree 365 (packet i true) (packet i false)=true := by decide +kernel
  refine ⟨?_,by rw [a.read.2.2,c.read.2.2];decide⟩
  intro i h
  simpa using (a.data.replace (by decide) (p l) i h).symm.trans (c.data i (by omega))

def finalCheck (k n a z : Nat) (plan : List Bool) :=
  (elapsed plan == 13*k) &&
  checkSteps z 439 (19*k+n) (join 1 (19*k) (prior k) a) plan

theorem finish {k : Nat} {n a : Nat} {d : List Bool} (h : LeftEq x (clock k y))
    (input : Has x 0 n a) (room : 19*k ≤ 12574)
    (cert : finalCheck k n a (packet l b) d = true) : Port (frame x k) y l b := by
  have prev : Has x (-19*(k:Int)) (19*k) (prior k) := by
    have f := before (x:=ground) (fun _ _ => rfl) k room
    intro i hi
    rw [h _ (by omega),command_word k y _ (by omega) (by omega),f i hi]
  rw [finalCheck,Bool.and_eq_true,beq_iff_eq] at cert
  have body : Has x (-19*(k:Int)+↑(19*k)) n a := by
    rw [show -19*(k:Int)+↑(19*k)=0 by omega]
    exact input
  have e := sound (prev.append body) cert.2
  rw [cert.1] at e
  refine ⟨clock_read h,?_⟩
  intro i hi
  rw [e i hi,frame]
  congr 1
  omega

open Dense (Steps safe shielded)

def check (z : Nat) (k : Nat) (last : String) : List Nat → Steps → Nat → Nat → Bool
  | [],[],n,a => finalCheck k n a z (Stride.parse last)
  | q::qs,(m,p)::ps,n,a =>
    let v := join 1 19 q a
    let u := evolve v 13
    let d := Stride.parse p
    (elapsed d == 13) && checkSteps u m (19+n) v d && check z k last qs ps m u
  | _,_,_,_ => false

theorem run_all {k : Nat} {last : String} {qs : List Nat} {ps : Steps}
    {n a : Nat} (u : qs.all safe=true) (room : 19*k≤12574)
    (h : LeftEq x (Dense.load qs (Line.clock k y))) (v : Has x 0 n a)
    (ok : check (packet l b) k last qs ps n a=true) : Port (frame x (qs.length+k)) y l b := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,Nat.zero_add]
      exact finish h v room ok
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (shielded u.1) h
      have z : Has x (-19) 19 q := f
      have t := sound (z.append v) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (Dense.load qs (Line.clock k y)) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,frame]
        congr 1
        omega
      rw [List.length_cons,show qs.length+1+k=1+(qs.length+k) by omega,frame_add]
      exact ih u.2 e j ok.2

end Rule30.Two.Feedback.Control.Rear
