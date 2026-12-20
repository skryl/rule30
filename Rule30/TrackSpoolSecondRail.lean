import Rule30.TrackSpoolSecondBoard
import Rule30.TrackSpoolSecondHalt

/-! The two cursor bits and four mutually exclusive kinds of writes.
Early and late marks are repeated throughout the stock panels. The
middle group has eight distinct high positions in the transient. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

inductive Rail where
  | early | middle | last | single
  deriving DecidableEq, Repr

namespace Rail
def rank : Rail → Nat | early => 0 | middle => 1 | last => 2 | single => 3
def bit (u : Count) (b : Bool) : Rail → Bool
  | early => (u.step b).clear
  | middle => mid u b
  | last => late u
  | single => stopOne u b

def site (z : Int) (r i j : Nat) : Rail → Int
  | early => post z r-↑(20*(5*i+j)+8:Nat)
  | last => z-↑(20*(5*i+j)+16:Nat)
  | middle => origin z r-↑(switch[i]?.getD 0)
  | single => origin z r-21

def pad (z : Int) (i k : Nat) (v : Rail) :=
  z-↑(20*(48*(4*i+v.rank)+k)+1:Nat)
end Rail

variable {x : Row} {z : Int} {s r i j n : Nat} {b : Bool} {u : Count} {bs : Word}

theorem stripe (h : Cross.view x s z (width r)=Cross.fill (panel u) r)
    (l : i<r) (q : j<20) :
    (panel u)[j]?=some (Cross.raw x s (z-↑(20*i+j:Nat))) := by
  have t := Cross.look x s z (width r) (20*i+j) (by unfold width;omega)
  rw [h] at t
  have k (m a : Nat) (b : a<m) : (Cross.fill (panel u) m)[20*a+j]?=(panel u)[j]? := by
    induction m generalizing a with
    | zero => omega
    | succ m ih =>
      rw [Cross.fill]
      cases a with
      | zero => rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [small];omega)]
      | succ a =>
        rw [List.getElem?_append_right (by rw [small];omega),small,
          show 20*(a+1)+j-20=20*a+j by omega,ih _ (by omega)]
  rwa [k r i l] at t

theorem rails (h : Live x s z u r (b::bs)) (v : Rail)
    (q : 5*i+j<r) (l : v=.middle → i<8) :
    Cross.raw x s (v.site z r i j)=v.bit u b := by
  cases v
  · have p := stripe (parts h).2.2 q (show 8<20 by decide)
    rw [(persistent _).2.2.2.1] at p
    exact (Option.some.inj p).symm
  · have a := l rfl
    have w := indices (Count.parts h.1).1 a
    have k := Cross.look x s (origin z r) 100 _ w.1
    rw [(parts h).2.1,w.2] at k
    rw [Rail.site,List.getElem?_eq_getElem (show i<switch.length from a)]
    exact (Option.some.inj k).symm
  · have p := stripe (parts h).1 q (show 16<20 by decide)
    rw [(persistent _).2.2.2.2] at p
    exact (Option.some.inj p).symm
  have p := Cross.look x s (origin z r) 100 21 (by decide)
  have v := congrArg Prod.fst (observe (Count.parts h.1).1).2
  change (burst u b)[21]?=some (stopOne u b) at v
  rw [(parts h).2.1,v] at p
  exact (Option.some.inj p).symm

theorem cleared (h : Live x s z u r (b::bs)) (v : Rail)
    (q : 192*(i+1)≤r) (l : j<48) : Cross.raw x s (v.pad z i j)=false := by
  have f : v.rank<4 := by cases v <;> decide
  have p := stripe (parts h).1 (show 48*(4*i+v.rank)+j<r by omega) (show 1<20 by decide)
  rw [(persistent _).2.1] at p
  exact (Option.some.inj p).symm

def tail (z : Int) (r m : Nat) := z-↑(span r*(m-1))
def tap (z : Int) (r m : Nat) (second : Bool) :=
  post (tail z r m) r-↑(20*(r-1)+(if second then 8 else 5):Nat)
def cursor (u : Count) (second : Bool) := if second then u.clear else u.p

theorem last (h : Live x s z u r bs) (ne : bs≠[]) (q : 0<r) (second : Bool) :
    Cross.raw x s (tap z r bs.length second)=cursor (u.finish bs) second := by
  induction bs generalizing z u with
  | nil => contradiction
  | cons b bs ih =>
    by_cases l : bs=[]
    · subst bs
      rw [Count.finish,Count.finish,tap,tail,List.length_cons,List.length_nil,Nat.sub_self,
        Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      have t := (parts h).2.2
      cases second
      · have p := stripe t (show r-1<r by omega) (show 5<20 by decide)
        rw [(persistent _).2.2.1] at p
        exact (Option.some.inj p).symm
      have p := stripe t (show r-1<r by omega) (show 8<20 by decide)
      rw [(persistent _).2.2.2.1] at p
      exact (Option.some.inj p).symm
    have f : tail z r (b::bs).length=tail (lower z r) r bs.length := by
      have a := List.length_pos_iff.mpr l
      rw [tail,tail,List.length_cons,Nat.add_sub_cancel,
        show span r*bs.length=span r*(bs.length-1)+span r by
          conv => lhs;rw [show bs.length=bs.length-1+1 by omega]
          rw [Nat.mul_succ]]
      unfold lower
      omega
    rw [tap,f,←tap,ih (pass h).1 l,Count.finish]

theorem decisive {d : Nat} (h : Live x s z .none r bs) (ne : bs≠[]) (q : 0<r) :
    Cross.raw x s (tap z r bs.length true)=false ↔ Halts CTS.next CTS.halted (Depth.source d bs) := by
  rw [last h ne q,gate _ ne h.1];rfl

end Rule30.TrackSpool.Second
