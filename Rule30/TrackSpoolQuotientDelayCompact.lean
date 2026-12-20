import Rule30.TrackSpoolQuotientDelaySelectQueue

/-!
A code for a pair of optional one-bit appendants followed by an
arbitrary ordered suffix. A skipped appendant leaves a hole. The Rule
30 timing register physically compacts the two leading positions.
The special front weights replace the two ordinary one-bit weights.
They never depend on whether either appendant will be selected.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact
open Order (Word)
open HiddenFollow.Phase.Bridge (Arrival)
open HiddenTile (Strip)
open Ruler (frame)

def after (p : CTS.Program) (i : Fin p.size) :=
  Tag.next (p:=p) (Tag.next (p:=p) i)

def data (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) : Code :=
  (3,!a)::(11,!b)::Order.plan p (after p i) 16 w

def front (a b : Bool) := 3*a.toNat+11*b.toNat
def count (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :=
  front a b+16*Order.pending p (after p i) w

def board (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :=
  let v := data p i a b w
  signal (Order.field v) 0 v

def time (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :=
  age (data p i a b w)+3060*count p i a b w

theorem independent (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :
    (data p i a b w).map Prod.fst=3::11::Order.weights p (after p i) 16 w.length ∧
    (invert (data p i a b w)).map Prod.snd=a::b::w := by
  obtain ⟨l,r⟩ := Order.independent (p:=p) (after p i) 16 w
  simp [data,invert,l,r]

theorem delay (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :
    let v := data p i a b w
    bound v-sum v=count p i a b w := by
  let v := data p i a b w
  have e : sum (invert v)=count p i a b w := by
    simp only [v,data,invert,sum,Bool.not_not,Order.packed,count,Order.contents,front]
    cases a <;> cases b <;> simp <;> omega
  have h := (flip v).2.1
  change bound v-sum v=_
  omega

theorem arrives (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :
    Arrival (board p i a b w) 0 24 .low (time p i a b w) := by
  let v := data p i a b w
  have g := Delay.arrives (Order.field v) 0 v
  have e : bound v-sum v=count p i a b w := delay p i a b w
  rw [e] at g
  exact g

theorem table (a b : Bool) (m : Nat) : Digits.table (front a b+16*m)=Digits.table (front a b) := by
  rw [Digits.table,Digits.table,Digits.stamp,Digits.stamp,
    show 90*(front a b+16*m)%32=90*front a b%32 by omega]

theorem local_bits (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :
    let t := time p i a b w
    Strip (run (board p i a b w) t) (↑t-12) 12 (Digits.table (front a b)) := by
  let t := time p i a b w
  have e := Digits.read (d:=count p i a b w) (A:=age (data p i a b w))
    (arrives p i a b w) (z:=fun _ => false) (left _ _ _)
  change Strip (frame (board p i a b w) t) _ _ _ at e
  conv at e => arg 4;rw [count,table]
  intro _ n l
  have q := e n l
  rw [frame,show (0:Int)-12+↑n+↑t=↑t-12+↑n by omega] at q
  exact q

theorem outside (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :
    (∀r,r< -12 → board p i a b w r=false) ∧
    ∀r,top 0 (data p i a b w)+2521≤r → board p i a b w r=false := by
  refine ⟨?_,right _ _ _⟩
  intro r l
  rw [board,left _ _ _ _ (by omega),Order.field,Digits.install,if_neg (by omega)]

end Rule30.TrackSpool.Quotient.Delay.Compact
