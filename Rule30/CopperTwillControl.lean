import Rule30.CopperTwillMasks
import Rule30.DoubleRelayBobbinTrackCost

/-! Each letter carries its own mode. A broadcast bit is the parity of a set with at most one member. Prefix mode updates after each letter. Empty output slots implement halting. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open DoubleRelay.Bobbin
variable {α : Type} (c : Track.Controller α)

def gather (x : α) := c.kind x == .broadcast && c.flag x
def flag (x : α) := c.kind x == .prefix && c.flag x
def send (q : Bool) (x : α) := if c.kind x=.halt then [] else c.output q x
def slots (q : Bool) : List α → List (List α)
  | [] => []
  | x::w =>
    let b := q ^^ flag c x
    send c b x::slots b w

theorem consAcc (g : α → Bool) (x : α) (w : List α) :
    acc g (x::w)=(g x ^^ acc g w) := by
  rw [show x::w=[x]++w by rfl,accJoin,accOne]

theorem places (q : Bool) (w : List α) : (slots c q w).length=w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => simp [slots,ih]

theorem selected (q : Bool) (u : List α) (x : α) (v : List α) :
    (slots c q (u++x::v))[u.length]?=
      some (send c (q ^^ acc (flag c) u ^^ flag c x) x) := by
  induction u generalizing q with
  | nil => simp [slots,acc]
  | cons a u ih =>
    simp only [List.cons_append,slots,List.length_cons,List.getElem?_cons_succ,ih,
      consAcc,Bool.xor_assoc]

theorem collected (w : List α) (h : Track.Ready c w) :
    acc (gather c) w=if Track.kind c w=.broadcast then w.any c.flag else false := by
  have eq (v : List α) (f : ∀x∈v,c.kind x=Track.kind c w) :
      acc (gather c) v=if Track.kind c w=.broadcast then
        decide (Track.count c v%2=1) else false := by
    induction v with
    | nil => simp [acc,Track.count]
    | cons x v ih =>
      rw [consAcc,ih (fun y e => f y (List.mem_cons_of_mem _ e)),gather,f _ List.mem_cons_self]
      cases e : Track.kind c w <;> cases b : c.flag x <;> simp [Track.count,b]
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not];omega
  rw [eq _ h.2.1]
  split
  · rename_i g
    have l := h.2.2.2 g
    rw [Bool.eq_iff_iff,decide_eq_true_eq,List.any_eq_true]
    have r : 0<Track.count c w ↔ ∃x∈w,c.flag x=true := by
      simp [Track.count,List.length_pos_iff]
    rw [←r];omega
  rfl

theorem inactive {k : Track.Kind} (e : k≠.prefix) (q : Bool) (v : List α)
    (h : ∀x∈v,c.kind x=k) :
    (slots c q v).flatten=if k=.halt then [] else v.flatMap (c.output q) := by
  induction v with
  | nil => simp [slots]
  | cons x v ih =>
    have z : flag c x=false := by simp [flag,h _ List.mem_cons_self,e]
    rw [slots,z,Bool.xor_false,List.flatten_cons,send,h _ List.mem_cons_self,
      ih (fun y d => h y (List.mem_cons_of_mem _ d))]
    split <;> simp

theorem sweep (q : Bool) (v : List α) (h : ∀x∈v,c.kind x=.prefix) :
    (slots c q v).flatten=Track.sweep c q v := by
  induction v generalizing q with
  | nil => rfl
  | cons x v ih =>
    have z : flag c x=c.flag x := by simp [flag,h _ List.mem_cons_self]
    rw [slots,z,List.flatten_cons,send,h _ List.mem_cons_self,if_neg (by decide),
      ih _ (fun y d => h y (List.mem_cons_of_mem _ d))]
    rfl

def frames (w : List α) (e : Bool) := slots c (acc (gather c) w ^^ e) w

theorem step (w : List α) (h : Track.Ready c w) :
    (frames c w false).flatten=Track.step c w := by
  rw [frames,Bool.xor_false,collected c w h,Track.step]
  have g := h.2.1
  cases k : Track.kind c w <;> rw [k] at g
  · rw [inactive c (by decide) _ _ g];rfl
  · rw [inactive c (by decide) _ _ g];rfl
  · rw [sweep c _ _ g];rfl
  rw [inactive c (by decide) _ _ g];rfl

end Rule30.Copper.Twill
