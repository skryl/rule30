import Rule30.TwoRenewChainBank

/-! Exact spatiotemporal coordinates for a two-bank cascade. -/
namespace Rule30.Two.Renewal.Sign.Chain
open Recurrent (translate toggle)

def arrive (x : Row) (t : Nat) (d : Int) : Row := fun j => run x t (j-d)
def cut (x : Row) (u : Nat) (p : Int) := toggle (run x u) p
def shift (x : Row) (a : Int) : Row := fun j => x (j-a)

theorem compose (x : Row) (t u : Nat) (a b : Int) :
    arrive (arrive x t a) u b=arrive x (t+u) (a+b) := by
  funext j
  unfold arrive
  rw [translate,←run_add,show j-b-a=j-(a+b) by omega]

theorem offset (x : Row) (u : Nat) (p a : Int) :
    arrive (shift x a) u p=arrive x u (a+p) := by
  funext j
  unfold arrive shift
  rw [translate,show j-p-a=j-(a+p) by omega]

theorem toggle_arrive (x : Row) (u t : Nat) (p a : Int) :
    cut (arrive x t a) u p=shift (cut x (t+u) (p-a)) a := by
  funext j
  unfold shift cut arrive
  rw [toggle,toggle,translate,←run_add]
  simp only [show j=p ↔ j-a=p-a by omega]

theorem toggle_shift (x : Row) (u : Nat) (p a : Int) :
    cut (shift x a) u (a+p)=shift (cut x u p) a := by
  funext j
  unfold shift cut
  rw [toggle,toggle,translate]
  simp only [show j=a+p ↔ j-a=p by omega]

def Pair.duration (a : Pair) := 8+26*a.l
def Pair.offset (a : Pair) : Int := 8+18*a.l
def span (q : Query) (a : Pair) := q.elapsed a.k+a.duration
def drift (q : Query) (a : Pair) := q.distance a.k+a.offset

theorem end_site (a : Pair) (x : Row) : final a x=arrive x a.duration a.offset := by
  have z : main x=arrive x 8 8 := rfl
  funext i
  rw [final,raw,z,Pair.duration,Pair.offset]
  unfold arrive
  rw [translate,←run_add,show i-18*a.l-8=i-(8+18*a.l) by omega]

theorem contact (q : Query) (a : Pair) (z : Row) :
    arrive (source q a z) (q.elapsed a.k) (q.distance a.k)=call q a z :=
  (funext (q.exit_site _ _)).symm

theorem full (q : Query) (a : Pair) (z : Row) :
    arrive (source q a z) (span q a) (drift q a)=final a (call q a z) := by
  rw [end_site,←contact,compose];rfl

theorem touched (q : Query) (a : Pair) (z : Row) {i : Nat} (l : i<a.k) :
    arrive (cut (source q a z) (q.writeTime i) (q.writeSite i))
      (q.elapsed a.k-q.writeTime i) (q.distance a.k)=reroute q a z i := by
  let k := a.k-i-1
  have u : i+(k+1)=a.k := by unfold k;omega
  have r : high q a z=arrive (source q a z) (13*q.cost+10) (6*q.cost+6) :=
    funext (q.bank_site _)
  have g : change (high q a z) i=
      shift (cut (source q a z) (q.writeTime i) (q.writeSite i)) (6*q.cost+6) :=
    by rw [r];exact toggle_arrive _ _ _ _ _
  have p : reroute q a z i=arrive (change (high q a z) i) (15+26*k) (18*a.k) := by
    have v : 18*(a.k:Int)=18*(i+(k+1:Int)) := by omega
    rw [v]
    exact funext (aligned _ _ _)
  rw [p,g,offset]
  have t : q.elapsed a.k-q.writeTime i=15+26*k := by
    unfold Query.elapsed Query.writeTime;omega
  rw [t];rfl

theorem after_cut (q : Query) (a : Pair) (z : Row) {i : Nat} (l : i<a.k) :
    arrive (cut (source q a z) (q.writeTime i) (q.writeSite i))
      (span q a-q.writeTime i) (drift q a)=final a (reroute q a z i) := by
  rw [end_site,←touched q a z l,compose,drift]
  rw [show span q a-q.writeTime i=q.elapsed a.k-q.writeTime i+a.duration by
    unfold span Query.elapsed Query.writeTime;omega]

end Rule30.Two.Renewal.Sign.Chain
