import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteRepeat

/-!
A witness at one elapsed date, with all its recurrences, for each pair of legal initial rows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Time in these write guarantees is relative to the two *observed*
alerts. The shift p is a period for the two moving finite prefixes. -/
def Action (x y : Row) (r s m p : Nat) :=
  if m=0 then
    ∃d≤1,∀w,DoubleDrive x y (endAt r+16+d+p*w) (endAt s+16+d+p*w)
  else
    odd r=odd s ∧
    ∃d≤length (tap m)+4,∀w,Choice x y (endAt r+10+d+p*w)
      (endAt s+10+d+p*w) (tap m)

def Starts (x : Row) (r : Nat) (c : Bool) :=
  Head.Front x (-951) (endAt r) (odd r) c ∧
  cursor x (endAt r)=site (endAt r) (Head.front (odd r)) ∧
  Return x (endAt r) (cursor x (endAt r)) (Head.waitTicks (odd r) c)

variable {x y : Row} {r s m n p i j L N : Nat}

theorem starts (h : i≤N) (k : j≤N) (c : Bool) :
    Starts (initial N i j c) (pulses N i j) c :=
  ⟨(unscheduled h k c).1,(unscheduled h k c).2,repaired h k c⟩

theorem act (h : Live x r) (k : Live y s) (g : Digit m r s)
    (u : Period x L p) (v : Period y L p) (l : 123≤L) (t : tap m+2≤L) :
    Action x y r s m p := by
  unfold Action
  split
  · next z =>
      subst m
      obtain ⟨d,b,w⟩ := parityWrite h k g
      exact ⟨d,b,fun a => copyDouble u v a w l⟩
  have e : 1≤m := by omega
  obtain ⟨d,b,w⟩ := distinguish h k g e
  exact ⟨firstDigit g e,d,b,fun a => copyChoice u v a w t⟩

theorem covers (h : i≤N) (k : j≤N) (c : Bool)
    (g : depth N i j+1315+L<p) : Period (initial N i j c) L (2^p) :=
  periodic _ _ (patch h k c).2.2 _ _ (by omega)

def margin (N i j k v L : Nat) := max (depth N i j) (depth N k v)+1316+L

theorem margins (a b L : Nat) :
    a+1315+L<max a b+1316+L ∧ b+1315+L<max a b+1316+L := by omega

theorem program {k v : Nat} (a : i<2^n) (b : j<2^n) (d : k<2^n) (w : v<2^n)
    (e : Rear.cost j≤i) (f : Rear.cost v≤k) (l : m<n)
    (g : Digit m (i-Rear.cost j) (k-Rear.cost v)) (c z : Bool) :
    let N := extent n
    let x := initial N i j c
    let y := initial N k v z
    let r := pulses N i j
    let s := pulses N k v
    Starts x r c ∧ Starts y s z ∧
      ∀L,123≤L → tap m+2≤L →
        let P := 2^margin N i j k v L
        Period x L P ∧ Period y L P ∧ Action x y r s m P := by
  refine ⟨starts (legal a) (legal b) c,starts (legal d) (legal w) z,?_⟩
  intro L u t
  let p := margin (extent n) i j k v L
  have H := covers (legal a) (legal b) c (p:=p) (L:=L) (margins _ (depth (extent n) k v) L).1
  have K := covers (legal d) (legal w) z (p:=p) (L:=L) (margins (depth (extent n) i j) _ L).2
  exact ⟨H,K,act (entered (legal a) (legal b) c (Nat.le_refl _))
    (entered (legal d) (legal w) z (Nat.le_refl _)) (lifted e f l g) H K u t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
