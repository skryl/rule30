import Rule30.BobbinRelayRailTwinStageSignal

/-!
The ordinary and diagnostic versions share the same initial words.
The difference is confined to one generated cell at the contact date.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4000000

def span (k j : Nat) := 2+Zero.span k j
def cost (k j : Nat) := 1+Zero.cost k j
def feed (a : Bool) (k j : Nat) (s : Tape) := stock a (Turn.program k (Turn.supply j s))
def plateIn (a : Bool) (k j : Nat) (s : Tape) :=
  feed a k j (fillTrace (Flip.Reset.pulses (Zero.baseline k j)) s)
def choose (v : Bool) (k : Nat) := if v then 0 else k

variable {x s : Tape} {n i k j : Nat} {a : Bool}

theorem redirect (h : At x n (Short.line i)) (e : drop x n=feed a k j s) (v : Bool) :
    let y := replace (scan x) n v
    Pair (steps y 13) (n+span k j) (Turn.lead a) Turn.endMark
      (Turn.front a k j) (Turn.back (!v) k j) ∧ drop (steps y 13) (n+span k j)=s := by
  unfold feed at e
  obtain ⟨f,e⟩ := force h e v
  have t := iterate (k:=k) (s:=Rec.concat Turn.enter 1254 (Turn.supply j s))
    (w:=record) (l:=2932) (p:=132) (q:=rate (!v))
    (fun hn r v => advance hn r v) (by omega) f e
  simp only [Nat.zero_add] at t
  obtain ⟨w,d⟩ := Stage.unpack t.2
  have g := Turn.move (by omega) t.1 w
  have r := iterate (k:=j) (s:=s) (w:=Turn.after) (l:=3493) (p:=Turn.speed a) (q:=30)
    (fun hn t z => Turn.next hn t z) (by omega) g d
  rw [show n+span k j=n+46+2932*k+1254+3493*j by unfold span Zero.span;omega]
  exact r

theorem unchanged (h : At x n (Short.line i)) (e : drop x n=stock a s) :
    replace (scan x) n (i != 0)=scan x := by
  funext r
  rw [replace]
  split
  · subst r;exact (tap h e).1.symm
  rfl

theorem ordinary (h : At x n (Short.line i)) (e : drop x n=feed a k j s) :
    Pair (steps x 12) (n+span k j) (Turn.lead a) Turn.endMark
      (Turn.front a k j) (Turn.back (i==0) k j) ∧ drop (steps x 12) (n+span k j)=s := by
  have g := redirect h e (i != 0)
  dsimp only at g
  rw [unchanged h e,show (!(i != 0))=(i==0) by cases i <;> rfl,
    show steps (scan x) 13=steps x 12 by
      rw [steps_add _ 1 12]
      have u := cancel x 1
      exact congrArg (fun y => steps y 12) u] at g
  exact g

theorem returned (h : At x n (Short.line i)) (e : drop x n=plateIn a k j s) (v : Bool) :
    let y := replace (scan x) n v
    At (passes y (Zero.cost k j)) (n+span k j) (Short.line (choose v k)) ∧
    drop (passes y (Zero.cost k j)) (n+span k j)=s := by
  unfold plateIn at e
  obtain ⟨p,d⟩ := redirect h e v
  have t := Zero.trim p.backward
  have amount : Turn.back (!v) k j=choose v k+Zero.baseline k j := by
    cases v <;> simp [choose,Zero.baseline,Turn.back,rate] <;> omega
  rw [amount,Flip.Reset.includePulses] at t
  obtain ⟨u,g⟩ := At.take t
  unfold At at u
  rw [Flip.Reset.lengths] at u g
  have f := restore _ u d
  have q : 15*Zero.baseline k j=13+Zero.cost k j := by
    unfold Zero.cost Zero.baseline Turn.back;omega
  rw [q,passes_add,reverse_cancel] at g f
  rw [Flip.common] at g
  exact ⟨(At.take g).1,f⟩

theorem execute (h : At x n (Short.line i)) (e : drop x n=plateIn a k j s) :
    At (passes x (cost k j)) (n+span k j) (Short.line (Zero.result k i)) ∧
    drop (passes x (cost k j)) (n+span k j)=s := by
  have c := returned h e (i != 0)
  dsimp only at c
  rw [unchanged h e,show choose (i != 0) k=Zero.result k i by cases i <;> rfl] at c
  rw [cost,passes_add]
  exact c

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
