import Rule30.DoubleRelayAltPath

/-!
One invariant suffices on all post-comparison launches, before and
after any selector interventions. Its parameter u is the final bit.
At each common DECJZ X the actual bit is u XOR the parity of w−1.
-/
namespace Rule30.Two.RelayAlt
open Recurrent Feedback.Wall
open Choice (board center distance)
open Choice.Index (tag)
open RelayTrack (Matches)
open Ferry (Valid)
open Loop (up gap slots span base upper config)

structure Live (x y : Nat) (g : Bool) (a : Stage) (u : Bool) (z : Row) : Prop where
  later : Later a
  matched : Matches Stage.mask (up x y) (up y x) g (1040*pass x y a) z
  physical : ∃ r, Ready r a.left (gap x y) a (u ^^ odd a.turns) (padding x y) ∧
    z=board r a.left (padding x y)

variable {x y t b : Nat} {a c : Stage} {g u : Bool} {z : Row}

theorem enter (p : Stage.Legal (gap x y) a) (q : Later a) (g : Bool) :
    Live x y g a (result x y g) (run (install x y g) (1040*pass x y a)) := by
  obtain ⟨r,v,_,w⟩ := arrive p q g
  exact ⟨q,fun _ _ => rfl,r,v,w⟩

theorem Later.next (h : Later a) : Later a.next := by
  cases a with
  | pair i j => exact False.elim (h _ _ rfl)
  | collect r | out r | back r | move r | give r => cases r <;> simp [Later,Stage.next]

theorem Later.final (p : Later a) (u : Bool) : a.final (u ^^ odd a.turns)=u := by
  rw [Stage.final,p.side]
  cases odd a.turns <;> cases u <;> rfl

theorem Later.inverted (p : Later a) (u f : Bool) :
    a.final (u ^^ f)=(a.final u ^^ f) := by
  rw [Stage.final,Stage.final,p.side,p.side]
  cases u <;> cases f <;> cases odd a.turns <;> rfl

theorem Live.valid (o : Live x y g a u z) : Stage.Legal (gap x y) a := by
  obtain ⟨_,v,_⟩ := o.physical;exact v.valid

theorem Live.credit (o : Live x y g a u z) :
    Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) := by
  obtain ⟨_,_,v,_⟩ := arrive o.valid o.later g
  exact v

theorem Live.limit (o : Live x y g a u z) : a.left≤slots x y := by
  have := Stage.short o.valid o.later
  rw [slots,upper];omega

theorem Live.view (o : Live x y g a u z) : View (a.source (u ^^ odd a.turns)) z := by
  obtain ⟨_,v,rfl⟩ := o.physical;exact v.view

theorem Live.alarm (o : Live x y g a u z) (t : Nat) :
    detector.fires (run z t) ↔ t=Choice.time a.left (padding x y) ∧ u=false := by
  obtain ⟨_,v,rfl⟩ := o.physical
  rw [v.alarm,o.later.final]

theorem Live.read (o : Live x y g a u z) (t : Nat) (p : t<1040) (l : t≤1040*a.left+8)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    current (run z t) b=a.checkpoint (u ^^ odd a.turns) t := by
  have m := o.matched.advance t
  have h := (found o.valid o.later).2.1
  have k : pass x y a≤slots x y := by unfold pass;omega
  rw [observed m p (by omega) (by omega),h]
  obtain ⟨r,v,rfl⟩ := o.physical
  exact v.located o.credit _ l

theorem Live.step (o : Live x y g a u z) (h : 0<a.left) :
    Live x y g a.next u (run z 1040) := by
  have l := Stage.lower a h
  have k := o.limit
  have t := o.matched.advance 1040
  rw [show 1040*pass x y a+1040=1040*pass x y a.next by unfold pass;omega] at t
  refine ⟨o.later.next,t,?_⟩
  obtain ⟨r,v,rfl⟩ := o.physical
  rw [l] at v ⊢
  have w := v.next
  have q := Stage.final_next a (u ^^ odd a.turns) h
  rw [o.later.final] at q
  rw [o.later.next.recover _ _ q] at w
  exact ⟨_,w,Choice.turn _ _ _⟩

theorem Live.advance (o : Live x y g a u z) (p : Stage.Legal (gap x y) c) (q : Later c)
    (l : c.left≤a.left) :
    Live x y g c u (run z (1040*(a.left-c.left))) := by
  generalize e : a.left-c.left=n
  induction n generalizing a z with
  | zero =>
    have v : a=c := by
      rw [← Stage.recover o.valid,← Stage.recover p,o.later.raw,q.raw,show a.left=c.left by omega]
    subst a;exact o
  | succ n ih =>
    have h := Stage.lower a (by omega)
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (o.step (by omega)) (by omega) (by omega)

def start (d w : Nat) := if w+1=d then Stage.collect 0 w else Stage.move 0 w

theorem start_facts (w : Nat) {d : Nat} (h : w<d) :
    let a := start d w
    Stage.Legal d a ∧ Later a ∧ a.left=base (w+1) ∧ a.turns=w ∧
    a.next=.out w 0 ∧ ∀ g, a.pick g=g ∧ a.at4 g=some (config .branch g (w+1) 0) := by
  unfold start;split <;> simp [Stage.Legal,Later,Stage.left,Stage.turns,Stage.next,Stage.pick,
    Stage.turn,Stage.at4] <;> omega

theorem Live.branch (o : Live x y g a u z) (w : Nat) (h : w<gap x y)
    (l : base (w+1)≤a.left)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let t := 1040*(a.left-base (w+1))+4
    let c := center (base (w+1)) (padding x y)
    let j := u ^^ odd w
    current (run z t) b=some (config .branch j (w+1) 0) ∧
    run z t (c+72)=j ∧ run z t (c+74)=j := by
  obtain ⟨p,q,e,k,_,r⟩ := start_facts w h
  have a0 := o.advance p q (by omega)
  have look := a0.read 4 (by decide) (by omega) hb
  obtain ⟨r0,v,w0⟩ := a0.physical
  dsimp only
  rw [← e,run_add,look,w0,← congrArg odd k]
  exact ⟨(r _).2,v.tape.at4.2,v.tape.at4.1⟩

end Rule30.Two.RelayAlt
