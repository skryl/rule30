import Rule30.Quad.GliderChoiceSeed
import Rule30.Quad.GliderChoiceFeedback

/-! The repeating background. One selected cell determines the
sign of an unbounded signed timing register. Both addresses keep
being used. A diagnostic change to the last selected write
of any triple reverses the sign of future drift. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet

def rate (q : Bool) : Nat := if q then 21356 else 21310
def waits (q : Bool) (m : Nat) := if q then 2*m else m

theorem loop_drop (m : Nat) : drop loop (3*m)=loop := by
  funext i
  rw [drop,loop,loop,show (3*m+i)%3=i%3 by omega]

theorem loop_step (q : Bool) (m : Nat) :
    state loop q (3*m+1)=(!(state loop q (3*m))) ∧
    state loop q (3*m+2)=(!(state loop q (3*m))) ∧
    state loop q (3*m+3)=state loop q (3*m) := by
  have a : state loop q (3*m+1)=(!(state loop q (3*m))) := by
    rw [state,show loop (3*m)=(true,false) by rw [loop,if_neg (by omega)]]
    cases state loop q (3*m) <;> decide
  have b : state loop q (3*m+2)=(!(state loop q (3*m))) := by
    rw [state,a,show loop (3*m+1)=(false,true) by rw [loop,if_pos (by omega)]]
    cases state loop q (3*m) <;> decide
  refine ⟨a,b,?_⟩
  rw [state,b,show loop (3*m+2)=(true,false) by rw [loop,if_neg (by omega)]]
  cases state loop q (3*m) <;> decide

theorem growth (q : Bool) (m : Nat) :
    state loop q (3*m)=q ∧ count loop q (3*m)=waits q m := by
  induction m with
  | zero => cases q <;> decide
  | succ m ih =>
    obtain ⟨a,b,c⟩ := loop_step q m
    rw [show 3*(m+1)=3*m+3 by omega]
    refine ⟨c.trans ih.1,?_⟩
    rw [count,count,count,a,b,c,ih.1,ih.2]
    cases q <;> simp [waits] <;> omega

theorem drift (q : Bool) (m : Nat) : level loop q (3*m)=if q then ↑m else -↑m := by
  rw [level,show 2*(3*m)=3*(2*m) by omega,(growth q (2*m)).2]
  cases q <;> simp [waits] <;> omega

theorem tempo (q : Bool) (m : Nat) : stamp loop q (3*m)=rate q*m := by
  rw [stamp,(growth q m).2]
  cases q <;> simp [rate,waits] <;> omega

variable {x : Row} {j : Int} {p q : Bool}

theorem Machine.forever (h : Machine x j q loop) (m : Nat) :
    Machine (frame x (rate q*m)) (site j (3*m)) q loop := by
  have a := (h.run (3*m)).2
  rwa [tempo,(growth q m).1,loop_drop] at a

theorem Machine.sweep (h : Machine x j q loop) (m : Nat) :
    (∀ k≤waits q m, Probe (frame x (clock (3*m)+46*k)) (bus j (3*m)) (!q) (k==waits q m)) ∧
    Read (frame x (stamp loop q (3*m+2)+2114)) (bus j (3*m+2)) q true false loop := by
  constructor
  · intro k e
    have z := h.visit (3*m) k (by rwa [(growth q m).2])
    rwa [(loop_step q m).1,(growth q m).1,(growth q m).2] at z
  have a := h.read (3*m+2)
  rw [(loop_step q m).2.2,(growth q m).1,show 3*m+2+1=3*(m+1) by omega,loop_drop] at a
  exact a

theorem Read.drift (h : Read x j p true false loop) (m : Nat) :
    Machine (frame x (4974+46*(!p).toNat+rate p*m)) (site (j-6513) (3*m)) p loop ∧
    Machine (frame (undo x j p) (4940+46*p.toNat+rate (!p)*m)) (site (j-6513) (3*m)) (!p) loop := by
  obtain ⟨_,_,_,_,_,a,b⟩ := h.chooseTime
  rw [add x,add (undo x j p)]
  exact ⟨a.forever m,b.forever m⟩

/-- With no finite prefix, the bit selected in the initial pair
determines both the return times and the sign of the timing register. -/
theorem selectedRate (q a b : Bool) (m : Nat) :
    let v := Table.pick a b q
    Machine (frame (seed [] q a b) (4974+46*v.toNat+(if v then 21310 else 21356)*m))
      (site (-6513) (3*m)) (!v) loop ∧
    level loop (!v) (3*m)=(if v then -↑m else ↑m) := by
  have g := (launch [] q a b).2
  rw [show program []=loop by funext i;simp [program]] at g
  have f := g.forever m
  rw [←add] at f
  have d := drift (!(Table.pick a b q)) m
  dsimp only
  rw [show (if Table.pick a b q then 21310 else 21356)=rate (!(Table.pick a b q))
    by cases Table.pick a b q <;> decide]
  exact ⟨f,d.trans (by cases Table.pick a b q <;> rfl)⟩

theorem tail_start (w : List Pair) (q a b : Bool) :
    let v := Table.pick a b q
    let i := 3*w.length
    Machine (frame (seed w q a b) (4974+46*v.toNat+stamp (program w) (!v) i))
      (site (-6513) i) (state (program w) (!v) i) loop := by
  have e : drop (program w) (3*w.length)=loop := by
    funext i
    rw [drop,program,dif_neg (by omega),loop,loop,show (3*w.length+i)%3=i%3 by omega]
  have z := ((launch w q a b).2.run (3*w.length)).2
  rwa [←add,e] at z

theorem unbounded (w : List Pair) (q a b : Bool) (m : Nat) :
    ∃ t j p n,m≤n ∧ ∀ k≤n, Probe (frame (seed w q a b) (t+46*k)) j p (k==n) := by
  let v := Table.pick a b q
  let i := 3*w.length
  let c := state (program w) (!v) i
  let t := 4974+46*v.toNat+stamp (program w) (!v) i
  have h : Machine (frame (seed w q a b) t) (site (-6513) i) c loop := tail_start w q a b
  refine ⟨t+clock (3*m),bus (site (-6513) i) (3*m),!c,waits c m,by cases c <;> simp [waits] <;> omega,?_⟩
  intro k e
  rw [Nat.add_assoc,add]
  exact (h.sweep m).1 k e

end Rule30.Quad.Glider.Choice
