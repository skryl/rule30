import Rule30.QueueDialFoldAge

/-! A forward shift on any unit-stride moving clock preserves its
header and every tap location. Match the shifted row to the later
ordinary start of the installed Frontier transmitter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Fast (Clock)
open Flare.Focus.Path (live)
open Ruler (frame)

private theorem transported (c : Clock) (g : c.P=1) (s j : Nat) :
    Rightmost (frame (frame c.x s) (2^j)) (frame c.x s) (c.tap j) := by
  have h := Ruler.front (c.change j) s
  rw [Clock.row,g,Nat.one_mul,←Ruler.add,Nat.add_comm,Ruler.add] at h
  exact h

def slide (c : Clock) (g : c.P=1) (s E : Nat) : Clock where
  x := frame c.x s
  d := c.d
  P := 1
  E := E
  B j := c.distance j
  H i l := by
    have h : ∀i≥c.d,frame c.x s i=c.x i := by
      have f := c.fixed s
      rwa [Clock.row,g,Nat.one_mul] at f
    rw [Ruler.same h _ _ l,h _ l,←g]
    exact c.H _ l
  L j := by
    rw [Nat.one_mul]
    exact (transported c g s j).1

theorem preserve (c : Clock) (g : c.P=1) (s E j : Nat) :
    (slide c g s E).tap j=c.tap j := by
  have h := (slide c g s E).change j
  rw [Clock.row,show (slide c g s E).P=1 from rfl,Nat.one_mul] at h
  exact h.unique (transported c g s j)

theorem header (c : Clock) (g : c.P=1) (s E : Nat) {p : CTS.Program}
    (h : Binary.Loaded c p) : Binary.Loaded (slide c g s E) p := by
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  have e := c.fixed s (c.d+↑i.val) (by omega)
  rw [Clock.row,g,Nat.one_mul] at e
  exact e

theorem slideAt (c : Clock) (g : c.P=1) (s E t : Nat) :
    (slide c g s E).row t=c.row (s+t) := by
  rw [Clock.row,Clock.row,show (slide c g s E).P=1 from rfl,g,Nat.one_mul,Nat.one_mul,Ruler.add]
  rfl

variable (p : Frontier.Route) (q : Request)
def start := run (Frontier.start p q.w q.b) (delta q)
def clock := slide (Frontier.sender p q.w q.b) rfl (delta q) (entry q)
def point (t : Nat) := Frontier.point p q.w q.b (delta q+t)

theorem loaded : Binary.Loaded (clock p q) Copper.Pad.program :=
  header _ _ _ _ (Frontier.table p q.w q.b)

theorem physical (t : Nat) (i : Int) :
    run (start p q) t (point p q t i)=(clock p q).row t i := by
  rw [start,←run_add,point,Frontier.observe,clock,slideAt,Frontier.read]

theorem alignedTap :
    (clock p q).tap (k q+1)=Frontier.pin q.w q.b := by
  rw [clock,preserve]
  exact Frontier.tap _ _ _ _ (Nat.le_refl _)

theorem genuine :
    let c := clock p q
    let t := activation q
    let j := k q
    let r := result q
    Binary.parse c 3 (c.row t) j (Parity.result r)=true ∧
    c.row t (c.tap (j+1))=r ∧
    run (start p q) t (point p q t (c.tap (j+1)))=r := by
  have h := (Binary.move (loaded p q) rfl (before q)).2.1
  change Binary.parse (clock p q) 3 ((clock p q).row (activation q)) (k q)
    (current q (k q)).tape=true at h
  rw [compared] at h
  have r : (clock p q).row (activation q) ((clock p q).tap (k q+1))=result q := by
    rw [clock,slideAt,dated,preserve]
    exact Frontier.raw p q.w q.b
  exact ⟨h,r,(physical _ _ _ _).trans r⟩

theorem advance (i : Nat) (h : live Copper.Pad.program q.v (i+1)) :
    let c := clock p q
    let t := strobe q i
    let s := current q i
    Binary.State c s t ∧ Binary.parse c 3 (c.row t) i s.tape=true ∧
    ∃r,0<r ∧ (∀z,Binary.Move c [2,1] (c.row t) z ↔ z=r) ∧
      t+r=strobe q (i+1) ∧ Binary.State c (CTS.next s) (t+r) :=
  Binary.move (loaded p q) rfl h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
