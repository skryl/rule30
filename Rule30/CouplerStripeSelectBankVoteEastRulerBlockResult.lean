import Rule30.CouplerStripeSelectBankVoteEastRulerBlockReading
import Rule30.CouplerStripeSelectBankVoteEastRulerBlockPlaces

/-! An arbitrarily long block of consecutive clocks
reads the same n-bit state on every phase. The operation repeats
indefinitely, enumerating all words at every phase on one orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Operation (x : Row) (j n s e : Nat) (p : Point) (q : Nat → Point)
    : Prop extends Setup x j n s e p q where
  sequence : Machine x j n p q
  phases : ∀b : Nat,0<b → b<count e → ∃r,Phase x s e b r ∧ Codes x j p q r
  order : ∀i : Nat,2*i≤e → ∃r,Phase x s e (power i) r ∧
    ∀k : Nat,k<i → ∀v,Phase x s e (power k) v → v.slot<r.slot
  each : ∀m,∃k z,Round x j n p q m k z ∧
    ∀b r,Phase x s e b r → Reading x j n s e p q b r m k z
  reads : ∀m k z,Reads x j p q m k z →
    ∀b r,Phase x s e b r → Reading x j n s e p q b r m k z
  carries : ∀b r u v,Phase x s e b r → Phase x s e u v →
    Tracks (word x j p q r) (word x j p q v) ∧
    Tracks (word x j p q r) (waits x j p q v) ∧
    Tracks (waits x j p q r) (word x j p q v) ∧
    Tracks (waits x j p q r) (waits x j p q v)

variable {x : Row} {j n s e : Nat} {p : Point} {q : Nat → Point}

theorem operation (a : Setup x j n s e p q) (h : Seed x j) :
    Operation x j n s e p q := by
  have z := machine (a.window h) h
  refine ⟨a,z,?_,fun _ l => places h a.toBase l,?_,
    fun _ _ _ u _ _ d => reading a h d u,
    fun _ _ _ _ d y => (d.codes a.toBase h).turn (y.codes a.toBase h)⟩
  · intro b u v
    obtain ⟨r,d⟩ := a.toBase.phase h u v
    exact ⟨r,d,d.codes a.toBase h⟩
  intro m
  obtain ⟨k,r,u⟩ := z.each m
  exact ⟨k,r,u,fun _ _ d => reading a h d u.toReads⟩

theorem all (h : Seed x j) (a : Base x s e p q) (n : Nat) :
    ∃d : Nat,Operation x j n (s*(2*d+1)) e (send p d) (fun i => send (q i) d) := by
  obtain ⟨d,y⟩ := scale h a n
  exact ⟨d,operation y h⟩

theorem binary (w : List Bool) (l : Nat) :
    ∃s e p q,Scale (encode w) s ∧ 2*l<e ∧ Base (encode w) s e p q ∧
      ∀n : Nat,∃d : Nat,Operation (encode w) (w.length+32) n (s*(2*d+1)) e
        (send p d) (fun i => send (q i) d) := by
  have h := East.word w
  obtain ⟨s,_,c⟩ := bounded h
  obtain ⟨e,p,q,v,a⟩ := base h c.clock (2*l)
  exact ⟨s,e,p,q,c,v,a,all h a⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
