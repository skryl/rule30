import Rule30.DoubleLiveRouteTriple

/-!
Intervene at one input of one physical AND. The edited trace can
stand for a different valid command. A label change alters the
second half of the measured return, without changing the marker.
Every later packet of the original program remains available.
-/
namespace Rule30.Two.Grid.Triple
open Ray (Label Table State)
open Double.Live
open Mirror (place rev direction distance twice)

variable {m h t i j k d x y : Nat} {p w : Program m} {s : State m}
  {a b : Train} {z : Row} {v : Tape}

def edited (z : Row) (k : Nat) (pin : Pin) : Train := fun n =>
  if n<k then column z n
  else run (flip (run z (64*k+pin.phase))) (64*n+55-(64*k+pin.phase)) 1

theorem Fits.edited (g : Fits z v) (k : Nat) (pin : Pin) (n : Nat) :
    Triple.edited z k pin n=(edit v k pin n).out := by
  let w := seed (edit v k pin) z
  have f : Fits w (edit v k pin) := fits_seed _ _
  have r : ∀ i>0, z i=w i := by intro i l;simp [w,seed,show ¬i≤0 by omega]
  by_cases l : n<k
  · rw [Triple.edited,if_pos l,edit,if_neg (show n≠k by omega)]
    exact (g.gate n).2.2.2
  rw [Triple.edited,if_neg l,toggle g f r,← run_add,
    show 64*k+pin.phase+(64*n+55-(64*k+pin.phase))=64*n+55 by
      cases pin <;> simp [Pin.phase] <;> omega]
  exact (f.gate n).2.2.2

theorem Fits.other (g : Fits z v) (pin : Pin) (l : i≠k) :
    Triple.edited z k pin i=column z i := by
  rw [g.edited,edit,if_neg l]
  exact (g.gate i).2.2.2.symm

theorem Fits.disable (g : Fits z v) (pin : Pin) (u : column z k=true) :
    Triple.edited z k pin k=false := by
  rw [g.edited,edit,if_pos rfl]
  have e : (v k).out=true := (g.gate k).2.2.2.symm.trans u
  simp only [Lane.out,Bool.and_eq_true] at e
  cases pin <;> simp [Lane.out,Pin.toggle,e.1.1,e.1.2,e.2]

theorem later (e : ∀ i, i≠k → b i=a i) (l : k<length m) (r : 0<d) :
    block m b d=block m a d := by
  funext j
  have u := Nat.le_mul_of_pos_right (length m) r
  exact e (length m*d+j) (by omega)

theorem changed (g : Position p h x y t s a) (l : t<h)
    (v : Packet w s.pc (decide (0<s.x)) (decide (0<s.y)) b)
    (r : direction (exit (freeze w s) s)=direction (exit (freeze p s) s))
    (e : ∀ i, i≠k → b i=a i) (lo : 9≤k) (hi : k<length m) :
    ∃ d, Jump m b d ∧ Position p h x y (t+1) (next w s) (block m b d) := by
  have f := g.packet (Nat.le_of_lt l)
  obtain ⟨i,j,c,g⟩ := g
  obtain ⟨u,z⟩ := c.cap (Nat.le_of_lt l)
  let q := direction (exit (freeze w s) s)
  have prior : direction (route m a)=q := (congrArg direction f.route).trans r.symm
  have fresh : direction (route m b)=q := congrArg direction v.route
  have small : q<6 := Mirror.dir_lt _ _
  obtain ⟨first,back,last⟩ := reach_mark g (Nat.le_of_lt l) u z prior small
  have agree (d : Nat) : hit m b d=hit m a d := by
    rw [hit,hit,prior,fresh]
    cases d with
    | zero =>
      rw [block_zero,block_zero,beacon,beacon,e 0 (by omega),e (q+3) (by omega)]
    | succ d => rw [later e hi (Nat.succ_pos d)]
  let n := distance h t i j s.pc q
  obtain ⟨d,h',e'⟩ := Mirror.timing c l (freeze w s)
  have pos : 0<n := d
  have f' : First m b n := by
    simp only [First,agree]
    exact first
  have time : wait m b n=twice n s.pc.val
      (destination s.pc.val (exit (freeze w s) s)) (rev t) := by
    rw [wait,v.label,v.route,later e hi pos,back];rfl
  have reach : n<wait m b n := by rw [time];exact h'
  refine ⟨wait m b n,⟨n,f',?_,rfl,pos,reach⟩,_,_,(c.next l (freeze w s)).1,?_⟩
  · rw [later e hi pos,last,decide_eq_false (by omega)]
  rw [later e hi (Nat.lt_trans pos reach),time,next,← e']
  exact g.after _

theorem Visit.limit (u : Visit m a t i) (b : Last m (block m a i))
    (v : Visit m a j k) : j≤t := by
  induction v with
  | start => omega
  | @more n r d w x ih =>
    by_cases e : n=t
    · subst n
      rw [w.unique u] at x
      exact False.elim (b.closed x)
    omega

end Rule30.Two.Grid.Triple
