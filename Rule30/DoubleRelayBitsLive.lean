import Rule30.DoubleRelayBitsPath

/-!
One invariant suffices on all post-comparison launches, before and
after any selector interventions. Its parameter u is the final bit.
At each common DECJZ X the actual bit is u XOR the parity of the
lower binary digits of the current group count.
-/
namespace Rule30.Two.RelayBits
open Recurrent Feedback.Wall
open Choice (board center distance)
open Choice.Index (tag)
open RelayTrack (Matches)
open Ferry (Valid)
open RelayAlt (odd)

structure Live (x y : Nat) (g : Bool) (a : Stage) (u : Bool) (z : Row) : Prop where
  later : Stage.Later a
  matched : Matches Stage.mask (up x y) (up y x) g (1040*pass x y a) z
  physical : ∃ r, Ready r a.left (gap x y) a (u ^^ parity a.magnitude) (padding x y) ∧
    z=board r a.left (padding x y)

variable {x y t b : Nat} {a c : Stage} {g u : Bool} {z : Row}

theorem enter (p : Stage.Legal (gap x y) a) (q : Stage.Later a) (g : Bool) :
    Live x y g a (result x y g) (run (install x y g) (1040*pass x y a)) := by
  obtain ⟨r,v,_,w⟩ := arrive p q g
  exact ⟨q,fun _ _ => rfl,r,v,w⟩

theorem Stage.Later.final (p : Stage.Later a) (u : Bool) : a.final (u ^^ parity a.magnitude)=u := by
  rw [Stage.final,p.side]
  cases parity a.magnitude <;> cases u <;> rfl

theorem Stage.Later.inverted (p : Stage.Later a) (u f : Bool) :
    a.final (u ^^ f)=(a.final u ^^ f) := by
  rw [Stage.final,Stage.final,p.side,p.side]
  cases u <;> cases f <;> cases parity a.magnitude <;> rfl

theorem Live.valid (o : Live x y g a u z) : Stage.Legal (gap x y) a := by
  obtain ⟨_,v,_⟩ := o.physical;exact v.valid

theorem Live.credit (o : Live x y g a u z) :
    Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) := by
  obtain ⟨_,_,v,_⟩ := arrive o.valid o.later g
  exact v

theorem Live.limit (o : Live x y g a u z) : a.left≤slots x y := by
  have := Stage.short o.valid o.later
  rw [upper];omega

theorem Live.view (o : Live x y g a u z) : View (a.source (u ^^ parity a.magnitude)) z := by
  obtain ⟨_,v,rfl⟩ := o.physical;exact v.view

theorem Live.alarm (o : Live x y g a u z) (t : Nat) :
    detector.fires (run z t) ↔ t=Choice.time a.left (padding x y) ∧ u=false := by
  obtain ⟨_,v,rfl⟩ := o.physical
  rw [v.alarm,o.later.final]

theorem Live.read (o : Live x y g a u z) (t : Nat) (p : t<1040) (l : t≤1040*a.left+8)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    current (run z t) b=checkpoint a (u ^^ parity a.magnitude) t := by
  have m := o.matched.advance t
  have h := (found o.valid o.later).2.1
  have k : pass x y a≤slots x y := by unfold pass;omega
  rw [observed m p (by omega) (by omega),h]
  obtain ⟨r,v,rfl⟩ := o.physical
  exact v.located o.credit _ l p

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
  have q := Stage.final_next a (u ^^ parity a.magnitude) h
  rw [o.later.final] at q
  rw [o.later.next.recover _ _ q] at w
  exact ⟨_,w,Choice.turn _ _ _⟩

theorem Live.advance (o : Live x y g a u z) (p : Stage.Legal (gap x y) c) (q : Stage.Later c)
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

theorem entry_test (w : Nat) (h : 0<w) (g : Bool) :
    checkpoint (Stage.entry w) g 4=some (branch w g) := by
  unfold Stage.entry
  split
  · rename_i e
    rw [show branch w g=branch (2*(w/2)+1) g by rw [show 2*(w/2)+1=w by omega]]
    cases g <;> rfl
  rw [show branch w g=branch (2*(w/2-1+1)) g by rw [show 2*(w/2-1+1)=w by omega]]
  cases g <;> rfl

theorem Live.branch (o : Live x y g a u z) (w : Nat) (h : Prefix (gap x y) w)
    (l : 2*w≤a.left)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let t := 1040*(a.left-2*w)+4
    let c := center (2*w) (padding x y)
    let j := u ^^ parity w
    current (run z t) b=some (RelayBits.branch w j) ∧
    run z t (c+72)=j ∧ run z t (c+74)=j := by
  have e := Stage.entry_size w h.bounds.1
  have k := Stage.entry_group w h.bounds.1
  have a0 := o.advance (Stage.entry_valid h) (Stage.entry_later w) (by omega)
  have look := a0.read 4 (by decide) (by omega) hb
  obtain ⟨r0,v,w0⟩ := a0.physical
  dsimp only
  rw [← e,run_add,look,w0,← congrArg parity k]
  exact ⟨entry_test w h.bounds.1 _,v.tape.at4.2,v.tape.at4.1⟩

def lane (x y : Nat) (g : Bool) (w : Nat) := result x y g ^^ parity w

theorem repeated (x y w : Nat) (g : Bool) (h : Prefix (gap x y) w)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := slots x y-2*w
    let t := 1040*k+4
    let c := center (2*w) (padding x y)
    let z := run (install x y g) t
    current z b=some (branch w (lane x y g w)) ∧
    z (c+72)=lane x y g w ∧ z (c+74)=lane x y g w := by
  have e := Stage.entry_size w h.bounds.1
  have o := enter (Stage.entry_valid h) (Stage.entry_later w) g
  have u := o.branch w h (by omega) hb
  dsimp only at u ⊢
  rw [pass,e,Nat.sub_self] at u
  rw [run_add]
  exact u

end Rule30.Two.RelayBits
