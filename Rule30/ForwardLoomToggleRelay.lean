import Rule30.ForwardLoomToggleDelay

/-! The two modes occur alternately on one untouched positive Relay
run, before a single fixed first alarm. The one-cell changes below
are separate diagnostics on rows sampled from that run. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Memory (raw)
open Center.Reverse (word)

def leading (y : Nat) :=
  let w := (bit 46).toNat+2*(Rounds.cycle y%2048)
  let v := Center.driven w (bit 45)%2048
  Center.driven v (bit 84)%1024

private theorem tick (x : Row) (a : Int) (k : Nat) :
    word (step x) a k=Center.driven (word x a (k+1)) (x (a-1))%2^k := by
  have e := Center.Masks.word_next x (a-1) k
  rw [Int.sub_add_cancel] at e
  exact e

variable {x : Row} {n m y : Nat}

theorem emission (h : Armed x (site n)) (u : Rotor.Front.Pair.Compass.Queue.Fast.Top x (site n) y)
    (g : Rounds.due y=true) (f : leading y=817) :
    Packet (run x (11+2)) n false := by
  rw [Rounds.due,Bool.not_eq_true',beq_eq_false_iff_ne] at g
  have a := h.emitted (by rw [Rounds.reading h u];exact g)
  have p : Base (run x 11) (site n) 47 := a.1
  have q : Base (step (run x 11)) (site n) 86 := a.next.1
  have r : word (step (step (run x 11))) (atSite n) 10=817 := by
    rw [tick,tick,p _ (by dsimp [atSite];omega),q _ (by dsimp [atSite];omega),
      word,p _ (by dsimp [atSite];omega),
      show atSite n+1=site n by dsimp [atSite];omega,
      Rounds.packed (Rounds.path h u (by decide : 11≤11)) 11,
      show 47+(atSite n-1-site n)=45 by dsimp [atSite];omega,
      show 86+(atSite n-1-site n)=84 by dsimp [atSite];omega,
      show 47+(atSite n-site n)=46 by dsimp [atSite];omega]
    exact f
  rw [run_add]
  refine ⟨a.next.next.1,?_⟩
  change (profile false 0).testBit (word (step (step (run x 11))) (atSite n) 10)=true
  rw [r]
  decide +kernel

theorem launch (n m : Nat) :
    Packet (run (Relay.board n (Relay.after m true)) 189) n false := by
  let check := fun u => Rounds.due u && (leading u==817)
  have e : Rounds.waits check 16 (Relay.fuel (Relay.after m true))=true := by
    rw [Relay.fuel,Relay.payload]
    decide +kernel
  obtain ⟨_,g,q,r,_⟩ := Rounds.through (Relay.ready n _) (Rounds.initial n _) e
  rw [show 189=11*16+(11+2) by decide,run_add]
  rw [show check=fun u => Rounds.due u && (leading u==817) from rfl,
    Bool.and_eq_true,beq_iff_eq] at g
  exact emission q r g.1 g.2

def visit (m n : Nat) := depth m+189+26*(8*depth m-n)
def sample (m n : Nat) := run (raw m true) (visit m n)

theorem transit (h : n≤8*depth m) : Packet (sample m n) n (mark n) := by
  rw [sample,visit,run_add,run_add,raw,Relay.arrivalRow]
  apply journey
  rw [show n+(8*depth m-n)=8*depth m by omega,
    show mark (8*depth m)=false by unfold mark;exact decide_eq_false (by omega)]
  exact launch _ _

theorem monitor (h : n≤8*depth m) :
    (sample m n) (atSite n+2)=false ∧
    (sample m n) (atSite n+4)=(!mark n) ∧
    visit m n+(16+26*n)=205+209*depth m ∧
    first (sample m n) (16+26*n) ∧
    (rings (raised (sample m n) n) ↔ n%2=0) := by
  have p := transit h
  refine ⟨p.tag.2,p.tag.1,by dsimp [visit];omega,p.report,?_⟩
  rw [p.control,mark,decide_eq_false_iff_not]
  omega

theorem alternating (h : n<4*depth m) :
    visit m (2*n+1)+26=visit m (2*n) ∧
    ¬rings (raised (sample m (2*n+1)) (2*n+1)) ∧
    first (raised (sample m (2*n)) (2*n)) (27+26*(2*n)) := by
  have p := transit (show 2*n+1≤8*depth m by omega)
  have q := transit (show 2*n≤8*depth m by omega)
  rw [show mark (2*n+1)=true by unfold mark;exact decide_eq_true (by omega)] at p
  rw [show mark (2*n)=false by unfold mark;exact decide_eq_false (by omega)] at q
  exact ⟨by dsimp [visit];omega,p.suppressed,q.delayed⟩

end Rule30.ForwardLoom.Toggle
