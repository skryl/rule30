import Rule30.HiddenFollowNandCheck

/-!
A repeatable NAND instruction. One operand is the raw output of the
previous instruction. The other is the bit at a fixed place in the
current plate 905 ticks later. The next boundary receives the result
and exactly the same pulse protocol after a total of 1854 ticks.
-/
namespace Rule30.HiddenFollow.Phase.Nand
open HiddenTile
open HiddenTile.Relay (put)
open HiddenTile.Fir (view)
open Ruler (frame)
open Bridge (Arrival)

def Port (x : Row) (j : Int) (a : Bool) := Arrival x j 30 (st a) (lag a)
def Stock (x : Row) (j : Int) (p : Nat) (d : Bool) := Strip x (j-2472) 2472 (slab d p)
def Pin (x : Row) (j : Int) (d a : Bool) := Strip x (j-2472) (room d a) (head d a)
def Force (x : Row) (j : Int) (u : Bool) := put (frame x 905) (j-1210) u

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2700

theorem cycle (d : Bool) : ∀p : Fin 34,
    slab d p.val<2^2472 ∧ eff (slab d p.val)=pair (p.val+16) ∧
    ∀q : Fin 4,eff q.val=pair p.val →
      tick (2^2472*q.val+slab d p.val)%2^2472=slab d (p.val+1) := by
  cases d <;> decide +kernel

theorem parts (d : Bool) (p : Nat) :
    slab d p<2^2472 ∧ eff (slab d p)=pair (p+16) ∧
    ∀q : Fin 4,eff q.val=pair p →
      tick (2^2472*q.val+slab d p)%2^2472=slab d (p+1) := by
  have z := cycle d ⟨p%34,by omega⟩
  dsimp only [slab,pair] at z ⊢
  rwa [Nat.mod_mod,show (p%34+16)%34=(p+16)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at z

variable {x : Row} {j : Int} {d a : Bool} {p t : Nat}

theorem Port.raw (h : Port x j a) : x j=a := by
  cases a
  · have u := h.2.1 0 (by decide)
    rw [show lag false=0 by rfl,Ruler.origin,Int.natCast_zero,Int.add_zero] at u
    exact u.trans (by decide)
  obtain ⟨q,y,v⟩ := (h.1 0 (by decide)).small
  have u := y 0 (by decide)
  rw [Ruler.origin,Int.natCast_zero,Int.add_zero] at u
  have z : ∀r : Fin 4,eff r.val=pair 30 → r.val.testBit 0=true := by decide
  exact u.trans (z q v)

theorem Stock.exposed (w : Stock x j p d) : Border x (j-2472) (p+16) :=
  ⟨_,fun i l => w i (by omega),(parts d p).2.1⟩

theorem Stock.wait (w : Stock x j p d) (e : ∀i,i<t → Border (frame x i) j (p+i)) :
    Stock (frame x t) j (p+t) d := by
  induction t with
  | zero => rw [Ruler.origin];exact w
  | succ t ih =>
    obtain ⟨q,u,v⟩ := (e t (by omega)).small
    have y := Pace.join (l:=2472) (ih (fun i l => e i (by omega))) u (parts d (p+t)).1
    exact y.next.trim (by decide) ((parts d (p+t)).2.2 q v)

theorem Port.arrive (h : Port x j a) (w : Stock x j 30 d) :
    Pin (frame x 905) j d a ∧ ∀i,i<905 → Border (frame x i) (j-2472) (46+i) := by
  have l : lag a≤905 := by cases a <;> decide
  have q : Packet.Has (view (frame x (lag a)) (j-2472)) 0
      (2472+(st a).width) (seed d a) := by
    have u := Pace.join (l:=2472) (w.wait h.1) h.2.1 (parts d (30+lag a)).1
    intro i m
    rw [view,Int.zero_add]
    exact (u i m).symm
  have v := (entrance d a).2.2
  obtain ⟨g,z⟩ := (Seven.begin q).advance v.2
  rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le l] at g
  constructor
  · intro i m
    have y := g i m
    rw [Int.zero_add] at y
    exact y.symm
  intro i m
  by_cases b : i<lag a
  · exact (w.wait (t:=i) (fun k e => h.1 k (by omega))).exposed.rephase (by omega)
  refine ⟨Packet.evolve (seed d a) (i-lag a),?_,?_⟩
  · intro k u
    have y := z (i-lag a) (by omega) k u
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega)] at y
    exact y
  rw [cleared (t:=i-lag a) v.1 (by omega),show 46+lag a+(i-lag a)=46+i by omega]

theorem Pin.raw (h : Pin x j d a) : x (j-1210)=d := by
  rw [show j-1210=j-2472+↑(1262:Nat) by omega,h 1262 (entrance d a).1]
  exact (entrance d a).2.1

theorem Pin.resume (h : Pin x j d a) (u : Bool) :
    Arrival (put x (j-1210) u) (j-2472) 951 (st (op a u)) (949+lag (op a u)) := by
  have f : Packet.Has (view (put x (j-1210) u) (j-2472)) 0 (room d a) (alter d a u) := by
    have e := Cascade.edit h 1262 u
    rw [show j-2472+↑(1262:Nat)=j-1210 by omega] at e
    intro i m
    rw [view,Int.zero_add]
    exact (e i m).symm
  obtain ⟨g,z⟩ := (Eight.begin f).advance (exit d a u).2
  rw [Tap.plane] at g
  refine ⟨?_,?_,by cases a <;> cases u <;> decide⟩
  · intro t l
    refine ⟨Packet.evolve (alter d a u) t,?_,cleared (exit d a u).1 l⟩
    intro k m
    have y := z t l k m
    rw [Tap.plane] at y
    exact y
  intro i l
  have y := g i l
  rw [Int.zero_add] at y
  exact y.symm

theorem Pin.send (h : Pin x j d a) (u : Bool) :
    Port (frame (put x (j-1210) u) 949) (j-2472) (op a u) ∧
    ∀i,i<949 → Border (frame (put x (j-1210) u) i) (j-2472) (951+i) := by
  obtain ⟨v,w,z⟩ := h.resume u
  rw [Ruler.add] at w
  refine ⟨⟨?_,w,by cases a <;> cases u <;> decide⟩,fun i l => v i (by omega)⟩
  intro i m
  rw [←Ruler.add]
  exact (v _ (by omega)).rephase (by omega)

theorem Pin.unchanged (h : Pin x j d a) : put x (j-1210) d=x := by
  funext i
  rw [put]
  split
  · subst i;exact h.raw.symm
  rfl

theorem Port.step (h : Port x j a) (w : Stock x j 30 d) :
    Port (frame x 1854) (j-2472) (op a d) ∧
    ∀i,i<1854 → Border (frame x i) (j-2472) (46+i) := by
  obtain ⟨q,r⟩ := h.arrive w
  have u := q.send d
  rw [q.unchanged,←Ruler.add] at u
  refine ⟨u.1,?_⟩
  intro i m
  by_cases l : i<905
  · exact r i l
  have e := u.2 (i-905) (by omega)
  rwa [←Ruler.add,Nat.add_sub_of_le (by omega),show 951+(i-905)=46+i by omega] at e

/-- Two raw inputs and the raw handoff wire, on one unedited orbit. -/
theorem nand (h : Port x j a) (w : Stock x j 30 d) :
    x j=a ∧ run x 905 (j-305)=d ∧
    run x 1854 (j-618)=(!(x j && run x 905 (j-305))) := by
  have y := (h.arrive w).1.raw
  have z := (h.step w).1.raw
  rw [frame,show j-1210+↑(905:Nat)=j-305 by omega] at y
  rw [frame,show j-2472+↑(1854:Nat)=j-618 by omega] at z
  exact ⟨h.raw,y,by rw [h.raw,y];exact z⟩

end Rule30.HiddenFollow.Phase.Nand
