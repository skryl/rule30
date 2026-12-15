import Rule30.CompassBellCrestTempoFieldCarryRondoTable

/-! All sixteen physical assignments at an intermediate marker. Every wrong assignment prevents the outgoing packet forever, including in the presence of arbitrary higher cells. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (put)
def assign (b : Int) (w : Input) (x : Row) :=
  Tower.trial (Tower.trial (Tower.trial (Tower.trial x (b+30) w.1) (b+6) w.2.1)
    (b+7) w.2.2.1) (b+8) w.2.2.2

def changed (w : Input) :=
  put (put (put (put seed 29 w.1) 5 w.2.1) 6 w.2.2.1) 7 w.2.2.2

def alternate : Input := (true,true,true,false)

variable {x y : Row} {b i : Int} {p n z : Nat} {w : Input}

theorem literal (b : Int) (w : Input) (x : Row) : pins b (assign b w x)=w := by
  simp only [pins,assign,Tower.trial,if_pos rfl,if_neg (by omega : b+30≠b+8),
    if_neg (by omega : b+30≠b+7),if_neg (by omega : b+30≠b+6),if_neg (by omega : b+6≠b+7),
    if_neg (by omega : b+6≠b+8),if_neg (by omega : b+7≠b+8)]
  rfl

theorem other (x : Row) (b : Int) (w : Input) (i : Int)
    (u : i≠b+30) (v : i≠b+6) (s : i≠b+7) (r : i≠b+8) : assign b w x i=x i := by
  simp [assign,Tower.trial,u,v,s,r]

theorem natural (a : pins b x=key) : assign b key x=x := by
  rw [←a,pins,assign,Tower.identity,Tower.identity,Tower.identity,Tower.identity]

theorem west (a : Lower x b p) (h : Has x (b+1) n z) :
    West (lay b p z) x (b+↑n) := by
  intro i l
  by_cases e : i≤b
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b-↑j := ⟨(b-i).toNat,by omega⟩
    rw [Canal.lower,a]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
  exact (Canal.upper _ _ _ j).trans (h j (by omega))

theorem copied {u : Int} (a : West x y u) (b : Int) (w : Input) :
    West (assign b w x) (assign b w y) u := by
  intro i l
  simp only [assign,Tower.trial,a _ l]

theorem applied (a : Pulse x (b+41)) (w : Input) :
    West (lay b 10 (changed w)) (assign b w (run x 24)) (b+49) := by
  have m := copied (west (down a).1 (down a).2) b w
  have g : assign b w (lay b 10 seed)=lay b 10 (changed w) := by
    rw [assign,show b+30=b+1+↑(29:Nat) by omega,Canal.Chime.set,
      show b+6=b+1+↑(5:Nat) by omega,Canal.Chime.set,
      show b+7=b+1+↑(6:Nat) by omega,Canal.Chime.set,
      show b+8=b+1+↑(7:Nat) by omega,Canal.Chime.set]
    rfl
  rw [g] at m
  exact m

theorem check (w : Input) :
    w=key ∨ w=alternate ∨ Canal.inspect Canal.sleeps 13 10 (changed w)=true := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem supplied {d : Stage} {v : Nat} {r : Int}
    (m : West (lay b p z) x r) (l : b+↑d.width≤r) (g : v∈d.free)
    (h : z%2^d.width=d.val v) : d.holds x b := by
  refine ⟨v,g,?_⟩
  intro j u
  rw [←h,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and,←m _ (by omega),Canal.upper]

theorem lock (a : Pulse x (b+41)) (h : w≠key) : Off (assign b w (run x 24)) b := by
  have m := applied a w
  rcases (check w).resolve_left h with rfl|f
  · exact closed ((m.trim (by omega)).copy (Canal.lower _ _ _))
      (supplied (v:=32) m (by rw [show gate24.width=47 from rfl];omega)
        (by decide) (by decide +kernel)) covered
  exact Beacon.hold f (m.trim (by omega))

end Rule30.ForwardLoom.Rondo
