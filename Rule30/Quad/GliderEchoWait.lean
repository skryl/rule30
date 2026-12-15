import Rule30.Quad.GliderEchoTurn

/-! Control the waiting cells even before the next station launch.
This covers an arbitrary unbounded number of pre-contact observations
after an intervention on the release bit. -/
namespace Rule30.Quad.Glider.Echo
open Ruler (frame add)
open Packet Choice
open Table (Stable)

variable {x : Row} {j : Int} {r t n : Nat} {q v : Bool}

theorem hold (h : Block x (j-5506) data r) (e : r%46=34) : x (j-2753-29)=false := by
  have a := h.align (u:=34) (by omega)
  rw [show j-2753-29=j-5506+↑(2724:Nat) by omega]
  exact (a 2724 (by decide)).symm.trans (by decide +kernel)

theorem early (h : Machine x j q wire) (e : t≤stamp wire q n+2114)
    (w : (42*n+2+t)%46=34) : frame x t (bus j n-29)=false := by
  obtain ⟨a,b⟩ := h.run n
  by_cases lt : t≤stamp wire q n
  · have u := (h.tape.more n).wait (t:=t) (p:=44+42*n) (fun k z => a _ (by omega)) (by omega)
    exact hold u.head.memory (by omega)
  have d := b.tape.head
  have f : Table.Port (frame x (stamp wire q n)) (site j n-2753+2753) (state wire q n) := by
    rw [Int.sub_add_cancel]
    exact b.port
  have g := (instruction (d:=drop wire n 0) d.front.read f).1
  let u := t-stamp wire q n
  have y : Stable (frame x (stamp wire q n)) (site j n-5506+↑data.width) 0 u := by
    rw [data,Kind.width,show site j n-5506+↑(2753:Nat)=site j n-2753 by omega]
    exact fun k z => g _ (by unfold u at z;omega)
  have z := d.memory.wait y (by decide)
  rw [←add,show stamp wire q n+u=t by unfold u;omega] at z
  exact hold z (by unfold u;unfold stamp at *;omega)

structure After (x : Row) (j : Int) (v : Bool) : Prop where
  waiting : Tape x j 38 wire
  seam : Stable x j 36 (time v)
  next : Machine (frame x (time v)) j (!v) wire

theorem change (h : Send x j q wire) (v : Bool) :
    After (Courier.set x (j+5) v) (j-3760) v := by
  have g : Courier.Below (Courier.set x (j+5) v) x j := by
    intro i hi
    rw [Courier.set,if_neg (by omega)]
  have a := h.tape.keep (g.mono (by omega))
  have f := Send.use (h.unit.keep (g.mono (by simp [Kind.width]))) a (h.port.replace v)
  exact ⟨a,f.1,f.2⟩

theorem rest (h : After x j v) (e : t≤time v+stamp wire (!v) n+2114)
    (w : (38+42*n+2+t)%46=34) : frame x t (bus j n-29)=false := by
  by_cases lt : t≤time v
  · have a := h.waiting.wait (t:=t) (p:=36) (fun k z => h.seam _ (by omega)) (by decide)
    exact hold (a n).memory (by omega)
  rw [show t=time v+(t-time v) by omega,add]
  exact early h.next (by omega) (by unfold time at *;omega)

theorem straight (q : Bool) (n : Nat) :
    state wire q n=q ∧ count wire q n=(if q then 0 else n) := by
  induction n with
  | zero => simp [state,count]
  | succ n ih =>
    have a : state wire q (n+1)=q := by rw [state,ih.1,wire];cases q <;> decide
    exact ⟨a,by rw [count,a,ih.2];cases q <;> simp⟩

theorem handoff (h : After x j v) (n : Nat) :
    frame x (time v+stamp wire (!v) n+2148) (bus j n-29)=(!v) := by
  have g := (h.next.visit n (count wire (!v) n) (Nat.le_refl _)).change.2
  rw [←add,(straight (!v) (n+1)).1,show (count wire (!v) n==count wire (!v) n)=true by simp,
    Bool.and_true,←add] at g
  rw [show time v+stamp wire (!v) n+2148=time v+(clock n+46*count wire (!v) n+34) by
    unfold stamp clock;omega]
  exact g

end Rule30.Quad.Glider.Echo
