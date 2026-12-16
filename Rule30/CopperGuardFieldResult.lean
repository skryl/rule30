import Rule30.CopperGuardFieldDates

/-!
A common physical station for two independent words. Arbitrarily
many fourth-sweep decisions are made before contact. At each width
every pair of inputs has a distinct physical launch time. On the
draining arm even the final source command depends on the data.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open ForwardLoom.Bobbin (P)

theorem varying (x y v : Word) (h : y.length=v.length) :
    endAt x y+25*v.count true=endAt x v+25*y.count true := by
  unfold endAt F C
  rw [h]
  omega

theorem alternatives (x y v : Word) (h : y.length=v.length) (e : y≠v) :
    issue x y≠issue x v ∧ T x.length y.length=T x.length v.length ∧
      (rig x.length y.length).due=(rig x.length v.length).due :=
  ⟨fun q => e (distinct rfl h q).2,by rw [h],by rw [h]⟩

theorem histories (x y u v : Word) (lx : x.length=u.length) (ly : y.length=v.length)
    (t : Nat) (l : t≤(rig x.length y.length).due) (j : Nat) :
    run (row x y) t (0-↑j)=run (row u v) t (0-↑j) := by
  have g : t≤(rig u.length v.length).due := by rw [←lx,←ly];exact l
  rw [uniform x y t l j,uniform u v t g j,lx,ly]

theorem copiesRead (x y : Word) (i : Nat) (l : i≤y.length+4) :
    let j := command x y+5*i
    date x y (j+1)<T x.length y.length ∧
      ∃ v : Word, Reads x y j j (flag x::v) ∧
        Reads x y (j+1) (j+1) (v++(if flag x then P else [])) := by
  exact ⟨before x y _ (by have := ready x y;omega),delivered x y i l⟩

theorem result (x y : Word) :
    let w := pack x y
    let z := encoding.row w
    let t := T x.length y.length
    let s := rig x.length y.length
    simulation.Rel (start x y) z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted (start x y)) ∧
    (Watched.alarm.eventually z ↔ true∉x) ∧
    (∀ i≤y.length+4, date x y (command x y+5*i+1)<t) ∧
    run z (issue x y) (cell x y)=flag x ∧
    run z t s.origin=flag x ∧ run (flipAt x y) (lag x y) s.origin=(!flag x) ∧
    (true∉x → Reads x y (endAt x y) (endAt x y) [] ∧ date x y (endAt x y)<t ∧
      Watched.Control.First z s.due ∧ ∀ i, ¬Watched.alarm.fires (edited x y i)) ∧
    (true∈x → (∀ i, ¬Watched.alarm.fires (run z i)) ∧
      Watched.alarm.fires (edited x y s.due)) := by
  refine ⟨begins x y,(correct x y).symm,(correct x y).symm.trans (halts x y),
    fun i l => (copiesRead x y i l).1,?_,?_,toggled x y,?_,?_⟩
  · rw [installed];exact literal x y
  · rw [installed];exact capture x y
  · intro h
    obtain ⟨g,f,b⟩ := spent x y h
    exact ⟨g,f,by rw [installed];exact b,veto x y h⟩
  intro h
  exact ⟨by rw [installed];exact quiet x y h,(ignite x y h).1⟩

end Rule30.Copper.GuardField
