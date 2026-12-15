import Rule30.DoublePortLocal
import Rule30.DoublePortSigned

/-!
Read residues from the signed installation without an input size, an
age or a bound on the current patch. Each trial inspects finitely many
moving rays. Incomplete fields give no answer. The first successful
trial certifies the record length and works at every precision from
then on, including after arbitrary further evolution.
-/
namespace Rule30.Double.Depth.Signed
open Ruler Rotor.Front.Pair.Compass
open Bell.Port (Lane)
open Mask (Table)

private def accepts (w : List Bool) :=
  let u := parse w
  let b := payload u.1 u.2
  decide (u.2.a=0 ∧ u.2.b%4=0 ∧ w.take b.length=b)

private theorem rejects (m : Table) (s : State) (a : s.a=0) (b : s.b%4=0)
    (n : Nat) (l : n<(payload m s).length) :
    accepts ((payload m s).take n)=false := by
  let w := (payload m s).take n
  let p := parse w
  let u := payload p.1 p.2
  change accepts w=false
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨g,h,r⟩ : p.2.a=0 ∧ p.2.b%4=0 ∧ w.take u.length=u := of_decide_eq_true on
  have t := List.take_append_drop u.length w
  rw [r] at t
  have eq : p=(m,s) := by
    have q : u++(w.drop u.length++(payload m s).drop n)=payload m s := by
      rw [← List.append_assoc,t]; exact List.take_append_drop _ _
    have e := parse_payload_append p.1 p.2 g h (w.drop u.length++(payload m s).drop n)
    change parse (u++_)=p at e
    rw [q,parse_payload m s a b] at e
    exact e.symm
  have d := congrArg List.length r
  unfold u w at d
  rw [eq,List.length_take,List.length_take] at d
  dsimp only at d
  omega

private theorem take_read (c : Lane) (n k : Nat) (h : n≤k) :
    (c.read k).take n=c.read n := by
  induction n generalizing c k with
  | zero => simp [Lane.read]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [Lane.read,Lane.read,List.take_succ_cons,ih _ k (by omega)]

def fetch (x : Row) (n : Nat) : Option (Table × State) :=
  let w := (Lane.mk 0 4096 x).read n
  if accepts w then some (parse w) else none

variable (m : Table) (s : State)

theorem fetch_aligned (n t : Nat) (d : 4096 ∣ t) :
    fetch (frame (master m s) t) n =
    if (bits m s).length≤n then some (m,anchor m s) else none := by
  let r := Lane.mk 0 4096 (frame (master m s) t)
  have ok := anchor_ok m s
  have raw (k : Nat) (l : (bits m s).length≤k) :
      ∃ v, r.read k=bits m s++v := by
    exact Lane.recovered (ready m (low m s)) (bits m s)
      (fun i hi => Lane.put_above _ _ i hi) d l
  change (if accepts (r.read n) then some (parse (r.read n)) else none)=_
  by_cases e : (bits m s).length≤n
  · obtain ⟨v,q⟩ := raw n e
    rw [q,if_pos e]
    have a := parse_payload_append m (anchor m s) ok.1 ok.2 v
    change parse (bits m s++v)=_ at a
    rw [accepts,a]
    simp only [bits,List.take_left,ok.1,ok.2,decide_true,true_and,if_true]
  obtain ⟨v,q⟩ := raw _ (Nat.le_refl _)
  rw [if_neg e,← take_read r n _ (Nat.le_of_not_ge e),q,
    List.take_append_of_le_length (Nat.le_of_not_ge e),bits,
    rejects m (anchor m s) ok.1 ok.2 n (Nat.lt_of_not_ge e),if_neg (by decide)]

/-- At most this many rays below the port suffice for one trial. -/
def reach (h k : Nat) := budget h+8192*2^k

/-- A trial with room for h bits of self-delimiting data.
On success report the phase, table and k+2 low digits per counter. -/
def probe (x : Row) (h k : Nat) : Option (Table × State) :=
  let d := 64*wait x
  let y := frame x d
  let lag := d+align y (budget h) 4096 k
  (fetch y h).map fun u =>
    (u.1,residue k (Mask.atTime u.1 u.2 (-↑(lag/64))))

theorem probe_local {x y : Row} {h k : Nat} (a : ∀ i≥ -(↑(reach h k):Int), x i=y i) :
    probe x h k=probe y h k := by
  have g := Ruler.same a (64*wait y)
  have r := lane_same g h (by unfold reach budget;omega)
  have u := align_same g (budget h) 4096 k (by unfold reach;omega)
  rw [probe,probe,wait_same a (by omega),u,fetch,fetch,r]

private theorem mod_age (s : State) (n d k : Nat) (h : 4096*2^k ∣ 64*n+d) :
    residue k (Mask.atTime m s (-↑(d/64)))=residue k (Mask.atTime m s n) := by
  obtain ⟨q,l⟩ := h
  have v : (n:Int)= -↑(d/64:Nat)+↑(64*2^k:Nat)*(q:Int) := by
    rw [← Int.natCast_mul,Nat.mul_assoc]
    rw [Nat.mul_assoc] at l
    omega
  exact (residue_blocks m s k _ q).symm.trans (by rw [← v])

private theorem at_master (h k n : Nat) :
    probe (frame (master m s) (64*n)) h k =
      if (bits m s).length≤h then some (m,residue k (Mask.atTime m (anchor m s) n))
      else none := by
  let d := 64*wait (frame (master m s) (64*n))
  let t := 64*n+d
  have a : 4096 ∣ t := wait_dvd _ _ (initial m s) n
  rw [probe,← add,fetch_aligned m s h t a]
  split
  · rename_i l
    have u : Meter (master m s) (budget h) :=
      meter (ready m (low m s)) rfl rfl _ l
    have b := aligned u (by decide : 0<4096) (Nat.dvd_refl _) t k a
    unfold t at b
    rw [Nat.add_assoc] at b
    dsimp only [Option.map]
    rw [mod_age m _ n _ k b]
  rfl

theorem probe_result (h k n : Nat) :
    probe (frame (install m s) (64*n)) h k =
      if (bits m s).length≤h then some (m,residue k (Mask.atTime m s n)) else none := by
  rw [install,← add,← Nat.mul_add,at_master,Int.natCast_add,← Mask.atTime_add,forward]

end Rule30.Double.Depth.Signed

namespace Rule30.Double.Depth.Signed
open Ruler Rotor.Front.Pair.Compass
open Bell.Port (Lane)

theorem fetch_local {x y : Row} {h : Nat} (a : ∀ i≥ -(↑(budget h):Int), x i=y i) :
    fetch x h=fetch y h := by
  rw [fetch,fetch,lane_same a h (by unfold budget;omega)]

end Rule30.Double.Depth.Signed
