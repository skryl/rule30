import Rule30.ForwardLoomGlassLocal

/-! Install the fixed periodic exterior after ageing. The finite
width now depends only on the table, local rule and number of
configured sites, even for arbitrarily long inputs. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)

variable {f : Rule} {c d : Clock} {i : Nat}

theorem Local.transport (h : Local f c i) (e : d.E=c.E)
    (g : ∀n, read (d.row n) (slot d i)=read (c.row n) (slot c i)) :
    Local f d i := by
  intro x b v k
  let a := launch (3*i) (b::v)
  let j := precision (3*i) (b::v)
  have l : d.tap j<slot d i-2 := by
    have w : 3*i+4<j := by unfold j precision;rw [List.length_cons];omega
    exact Int.lt_trans (d.decreasing w) (span d i)
  have t := (d.band x (d.row (d.offset a j)) j).mp k
  have u := h (c.row (c.offset a j)) b v ((c.band ..).mpr (by intros;rfl))
  rw [←u,←g,show c.offset a j=d.offset a j by rw [Clock.offset,Clock.offset,e]]
  apply alike
  intro z v w
  exact t z (by omega) (by have := bound d i;omega)

theorem Covers.localAt {p : Int} (h : Covers d c p) (l : p≤slot c i-2)
    (g : Local f c i) : Local f d i := by
  apply g.transport h.E
  intro n
  rw [h.point (j:=i) (by omega)]
  exact alike (fun z u _ => h.row _ _ (by omega))

namespace Deck
variable {r : Nat} (q : Deck r) (n e : Nat)

def edge := slot q.c n-2
def start : Row := fun i =>
  if i<q.edge n then bit (47+(i-q.edge n)) else q.c.row e i

theorem wall : Base (q.start n e) (q.edge n) 47 :=
  fun _ h => if_pos h

theorem upper (i : Int) (l : q.edge n≤i) : q.start n e i=q.c.row e i :=
  if_neg (Int.not_lt.mpr l)

theorem height : q.edge n≤q.c.d := by
  have := bound q.c n
  unfold edge
  omega

def finite : Clock where
  x := q.start n e
  d := q.c.d
  P := q.c.P
  E := e
  H := by
    intro j l
    have := q.height n
    rw [Ruler.same (q.upper n e) _ _ (by omega),q.upper n e _ (by omega)]
    exact (age q.c e).H _ l
  B k := (q.c.d-inspect (q.edge n) (2^(r+k))).toNat
  L k := by
    have := q.height n
    have := interior (q.edge n) (2^(r+k))
    rw [q.power,←Nat.pow_add,show q.c.d-↑(q.c.d-inspect (q.edge n) (2^(r+k))).toNat=
      inspect (q.edge n) (2^(r+k)) by omega]
    exact (q.wall n e).changed _

theorem lower : Covers (q.finite n e) (age q.c e) (q.edge n) :=
  ⟨rfl,rfl,rfl,q.upper n e⟩

theorem room (h : i≤n) : q.edge n≤slot (age q.c e) i-2 := by
  rw [show slot (age q.c e) i=slot q.c i from location ..]
  unfold edge
  rcases Nat.lt_or_eq_of_le h with u|u
  · have := below q.c u
    omega
  rw [u];omega

theorem locationAt (h : i≤n) : slot (q.finite n e) i=slot q.c i :=
  ((q.lower n e).point (by have := q.room n e h;omega : q.edge n≤slot (age q.c e) i)).trans
    (location ..)

theorem has (h : i≤n) (k : Ready f q.c i) : Local f (q.finite n e) i :=
  (q.lower n e).localAt (q.room n e h) (k.localAt e)

end Deck
end Rule30.ForwardLoom.Glass
