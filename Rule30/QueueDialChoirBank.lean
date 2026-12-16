import Rule30.QueueDialWeftResult

/-! Place an arbitrary message literally on each of a finite set of prescribed moving rows. Disjoint light cones protect every occurrence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


def target (w : Word) : Row := fun z => (w[z.toNat]?).getD false
def seed (w : Word) (t : Nat) :=
  Copper.stitch (fun _ => false) (target w) w.length t
def ink (w : Word) (t : Nat) :=
  List.ofFn fun i : Fin (w.length+2*t) => seed w t i.val
def pack (w : Word) : Nat → Word
  | 0 => []
  | t+1 => pack w t++ink w t
def base (w : Word) (t : Nat) := (pack w t).length

variable (w : Word)

theorem widths {v : Word} (h : w.length=v.length) (n : Nat) : base w n=base v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [base,base,pack,pack,List.length_append,List.length_append,ink,ink,List.length_ofFn,
      List.length_ofFn,←base,←base,ih,h]

theorem packed (t n : Nat) (l : t<n) (i : Nat) (g : i<w.length+2*t) :
    (pack w n)[base w t+i]?=some (seed w t i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
    · subst n
      rw [base,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,ink,
        List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),List.getElem_ofFn]
    have a := ih h
    have z : base w t+i<(pack w n).length := by
      apply Nat.lt_of_not_ge
      intro b
      rw [List.getElem?_eq_none (by omega)] at a;contradiction
    rw [List.getElem?_append_left z,a]

theorem projected {x : Row} {a : Int} {n : Nat}
    (h : ∀i : Nat,x (a+↑i)=((pack w n)[i]?).getD false) (t : Nat) (l : t<n)
    (j : Nat) (g : j<w.length) :
    frame x t (a+↑(base w t)+↑j)=w[j] := by
  let b := a+↑(base w t)
  have r : frame (slide x b) t j=frame (seed w t) t j := by
    refine light_cone ?_
    intro z v e
    have u := packed w t n l z.toNat (by omega)
    rw [slide,show z+b=a+↑(base w t+z.toNat:Nat) by unfold b;omega,h,u,Option.getD_some,
      Int.toNat_of_nonneg (by omega)]
  rw [frame,slideRun,slide,show (j:Int)+↑t+b=a+↑(base w t)+↑j+↑t by unfold b;omega,
      seed,Copper.lower _ _ _ _ _ (by omega),target,show (j:Int).toNat=j by omega,
      List.getElem?_eq_getElem g] at r
  exact r

def slot (q : Seal.Layout) (w : Word) (t : Nat) :=
  q.origin+↑(raw q.p).length+↑(base w t)

theorem exposed (q : Seal.Layout) {n : Nat} (h : q.w=pack w n)
    (t : Nat) (l : t<n) (j : Nat) (g : j<w.length) :
    frame q.board t (slot q w t+↑j)=w[j] := by
  apply projected w _ t l j g
  intro i
  rw [q.literal _ (by omega),Seal.Layout.rail,h,
    show (q.origin+↑(raw q.p).length+↑i-q.origin).toNat=(raw q.p).length+i by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
