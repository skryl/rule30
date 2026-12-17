import Rule30.BobbinChorusOrigin

/-! The same physical ray carries the masked high at every intervening launch, including birth and return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def wire (i k t : Nat) := site (delay i) t (depth i k)
def raw (i k t : Nat) := actual (delay i) t (wire i k t)
def baseBit (n i : Nat) (w : Word) :=
  (carrier n).row (age i (w++[false])-age 0 (Pin.input true true)) ((carrier n).tap (rank i w.length))

theorem parse (n i j : Nat) (w : Word) :
    Crossing.parse n true true i (actual n (tick i)) j w ↔ i=j ∧ w=Pin.tape i :=
  Crossing.unique n true true (Pin.forever i) j w

theorem coded (n : Nat) (l : 3≤i) (h : (Pin.tape i)[k]?=some true) :
    actual n (tick i) (site n (tick i) (depth i k))=(!baseBit n i ((Pin.tape i).take k)) := by
  obtain ⟨g,e⟩ := List.getElem?_eq_some_iff.mp h
  let y := Pin.tape i
  let w := y.take k
  let v := y.drop (k+1)
  have z : w.length=k := by unfold w;rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt g)]
  have f : Pin.tape i=w++true::v := by
    have u := (List.take_append_drop k (Pin.tape i)).symm
    rw [List.drop_eq_getElem_cons g,e] at u
    exact u
  have a : age 0 (Pin.input true true)≤age i (w++[false]) := by
    have b := Nat.pow_le_pow_right (by decide : 0<2) l
    have m : 0<body (w++[false]) := by
      rw [Queue.Binary.appended]
      have := Nat.two_pow_pos w.length
      simp only [body,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.mul_one];omega
    have q := Nat.mul_le_mul b (show 7≤2*body (w++[false])+5 by omega)
    exact Nat.le_trans (by decide +kernel : age 0 (Pin.input true true)≤2^3*7) q
  have u := Pin.date _ _ (Pin.forever i)
  unfold Pin.tape at f
  rw [f,Seam.difference] at u
  have b : Pin.elapsed true true i=age i (w++[false])-age 0 (Pin.input true true)+
      2^(i+1+w.length)*(true.toNat+2*body v) := by omega
  rw [Echo.site,depth,←(reach (n:=n) (r:=rank i k) (by unfold rank;omega)).2]
  change Crossing.moving n true true i ((carrier n).tap (rank i k))=(!baseBit n i w)
  rw [Crossing.seen,b,baseBit,rank,rank,←z,Echo.carrier,Clock.stride,
    decide_eq_true (by simp),Bool.xor_true]

theorem carried {u : Nat} (h : pending i k) (z : Born i k p j)
    (l : p<u) (g : u≤i+k) : -- u ranges from production through the head
    let a := i+k-u
    (Pin.tape u)[a]?=some true ∧
    raw i k (tick u)=(!baseBit (delay i) u ((Pin.tape u).take a)) := by
  have b : 2≤p := by
    obtain ⟨_,_,f,_,w⟩ := born h
    rw [(w _ _ z.2.1).1]
    exact f
  have e := retained z.2.2 (j:=u-(p+1)) (by omega)
  rw [show p+1+(u-(p+1))=u by omega,show i+k-(p+1)-(u-(p+1))=i+k-u by omega] at e
  refine ⟨e,?_⟩
  have m : depth i k=depth u (i+k-u) := by
    unfold depth rank
    rw [show i+1+k=u+1+(i+k-u) by omega]
  rw [raw,wire,m]
  exact coded _ (by omega) e

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
