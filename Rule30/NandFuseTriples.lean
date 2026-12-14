import Rule30.NandFuseToffoli

/-! A continuous stream of independently loaded triples. -/
namespace Rule30.NandFuse.Array.Triples
open Packet Plan.Packed Stride Pulse
open Forward.Cert (edit edited)

variable {s : Row} {a : Int} {n w : Nat} {c : Three}

theorem extract (h : Has s a n w) (long : 5 ≤ n) : raw w = view s a := by
  unfold raw view
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]
  simp

private def setWord (w : Nat) (v : Three) := edit (edit (edit w 0 v.p) 3 v.q) 4 v.r

theorem setting (v u : Three) :
    raw (word v) = v ∧ agree 9 (setWord (word v) u) (word u) = true := by
  rcases v with ⟨p,q,r⟩
  rcases u with ⟨x,y,z⟩
  decide +revert +kernel

theorem step (v : Three) :
    let w := evolve (word v) 2
    raw w = update v ∧ (w.testBit 1 == w.testBit 2) = enable false true v := by
  rcases v with ⟨p,q,r⟩
  decide +revert +kernel

theorem frame (h : Has s a 9 (word c)) : Frame s a false true := by
  intro v
  have e := edited (edited (edited h 0 v.p) 3 v.q) 4 v.r
  rw [Int.natCast_zero,Int.add_zero] at e
  have t := (e.replace (Nat.le_refl _) (setting c v).2).after (m:=5) 2 (by decide)
  have q : Has (cell (plant s a v) 2) a 5 (evolve (word v) 2) := by
    intro j hj
    rw [cell,show a+↑j+↑(2:Nat)=a+↑(2:Nat)+↑j by omega]
    exact t j hj
  have k := step v
  dsimp only at k
  rw [extract q (by decide),q _ (by decide),q _ (by decide)] at k
  exact k

def output (v : Three) := v.p ^^ (v.q && v.r)

theorem gate (v : Three) : second (enable false true v) (update v) = output v := by
  rcases v with ⟨p,q,r⟩
  decide +revert

abbrev Program := Nat → Three
def seed (p : Program) := machine.initial true p

theorem blank (p : Program) : Blank (seed p) (3:Nat) := by
  intro i hi
  simp [seed,Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    ones_bit,show machine.size=4 by rfl,show ¬i.toNat<4 by omega]

theorem ready (p : Program) (i : Nat) :
    machine.Ready (run (seed p) (clock i)) (index i) true (fun k => p (k+i)) := by
  induction i with
  | zero =>
    simp only [clock,Nat.mul_zero,run,index,Int.natCast_zero,Int.mul_zero,Nat.add_zero]
    exact machine.initialized valid true p
  | succ i ih =>
    have e := ih.next valid
    rw [show index i+↑machine.ticks-↑machine.width=index i-174 by
      change index i+(324:Int)-498=index i-174;omega] at e
    simp only [Nat.add_assoc,Nat.add_comm 1 i] at e
    rw [show clock (i+1)=clock i+324 by unfold clock;omega,
      show index (i+1)=index i-174 by unfold index;omega,run_add]
    exact e

def site (i : Nat) := left i-11

structure Event (s : Row) (i t : Nat) (v : Three) : Prop where
  before : view (cell s (t+286)) (site i) = v
  after : Has (cell s (t+287)) (site i) 9 (word (write v))

theorem before (p : Program) (i : Nat) :
    Has (cell (seed p) (clock i+286)) (site i) 11 (row286 (p i) >>> 94) := by
  have q := ready p i
  have a : Has (run (seed p) (clock i)) (index i-498) 498 (packet (write (p i))) := by
    have h := q.tape 0
    rw [Nat.zero_add] at h
    exact h
  have first := a.append (m:=4) (b:=9)
    (by rw [show index i-498+↑(498:Nat)=index i by omega];exact q.reg)
  have cert := staged (p i)
  have k := Stride.sound first cert.2.1
  rw [cert.1,← run_add] at k
  intro j hj
  rw [Nat.testBit_shiftRight,k _ (by omega),cell]
  congr 1
  unfold site left index clock
  omega

theorem event (p : Program) (i : Nat) : Event (seed p) i (clock i) (p i) := by
  have old := before p i
  have cert := staged (p i)
  have r := (old.after (m:=9) 1 (by decide)).replace (Nat.le_refl _) cert.2.2.2
  constructor
  · exact (extract old (by decide)).symm.trans cert.2.2.1
  intro j hj
  rw [show clock i+287=clock i+286+1 by omega,Writeback.step_rows,cell,
    show site i+↑j+↑(1:Nat)=site i+↑(1:Nat)+↑j by omega]
  exact r j hj

theorem Event.all {i t : Nat} (h : Event s i t c) :
    let a := site i
    view (cell s (t+287)) a = write c ∧
    view (cell s (t+289)) a = update (write c) ∧
    mode (cell s (t+289)) a = enable false true (write c) ∧
    cell s (t+291) a = output (write c) := by
  have g := ordinary (frame h.after)
  have k := (extract h.after (by decide)).symm.trans (setting (write c) c).1
  rw [k,gate,← Writeback.step_rows,← Writeback.step_rows] at g
  exact ⟨k,g⟩

theorem Event.replace {i t : Nat} (h : Event s i t c) (v u : Three) :
    let a := site i
    let s' := plant (cell s (t+287)) a v
    let r := cell s' 2
    view r a = update v ∧ mode r a = enable false true v ∧
    cell s' 4 a = output v ∧ cell (plant r a u) 2 a = second (enable false true v) u := by
  intro a s' r
  have g := frame h.after v
  refine ⟨g.1,g.2,?_,?_⟩
  · rw [show (4:Nat)=2+2 by decide,Writeback.step_rows,two_ticks,g.1,g.2,gate]
  rw [second_change,g.2]

end Rule30.NandFuse.Array.Triples
