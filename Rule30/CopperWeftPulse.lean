import Rule30.CopperWeftGate

/-! A fixed twelve-tick lag suffices for the entire three-state Switch family. Every sample is from site two. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Toggle (join Clear countdown deliver)

def pulse (x : Row) (t : Nat) := 12≤t ∧ run x (t-12) 2=false ∧ run x t 2=false
def detects (x : Row) := ∃t,pulse x t
def onset (x : Row) (t : Nat) := pulse x t ∧ ∀s<t,¬pulse x s

variable {x : Row} {b : State} {d : Nat}

theorem forward (h : ∀s<d,Clear (run x s) (d-s)) (q : Packet (run x d) 0 b)
    (t : Nat) (l : b=.first → t<d+15) :
    run (join x d) t 2=ref (↑t-↑d) := by
  by_cases e : t<d
  · rw [countdown (by omega) (fun s g => h s (by omega)),(h t e).western _ (by decide),approach,
      show -↑(d-t:Nat)=(↑t-↑d:Int) by omega]
  rw [show t=d+(t-d) by omega,run_add,(deliver h).1,show (↑(d+(t-d):Nat)-↑d:Int)=↑(t-d:Nat)
    by omega]
  by_cases g : b=.first
  · subst b;exact unchanged q _ (by have := l rfl;omega)
  exact latched q g _

theorem absent (h : ∀s<d,Clear (run x s) (d-s)) (q : Packet (run x d) 0 b)
    (t : Nat) (l : b=.first → t<d+15) : ¬pulse (join x d) t := by
  rintro ⟨g,a,c⟩
  rw [forward h q _ (fun e => by have := l e;omega)] at a
  rw [forward h q _ l] at c
  have z := separated (↑(t-12:Nat)-↑d)
  rw [show ↑(t-12:Nat)-↑d+12=(↑t-↑d:Int) by omega,a,c] at z
  simp at z

theorem answer (h : ∀s<d,Clear (run x s) (d-s)) (q : Packet (run x d) 0 b) :
    (b=.first → onset (join x d) (d+15)) ∧ (b≠.first → ¬detects (join x d)) := by
  constructor
  · intro e
    refine ⟨⟨by omega,?_,?_⟩,fun t l => absent h q _ (fun _ => l)⟩
    · rw [forward h q _ (fun _ => by omega),show ↑(d+15-12:Nat)-(↑d:Int)=3 by omega]
      decide
    subst b
    rw [run_add,(deliver h).1]
    exact missing q
  rintro e ⟨t,p⟩
  exact absent h q t (fun a => False.elim (e a)) p

theorem fixed {w : Tape} (h : Packet x (base w) b) :
    (w.foldl act b=.first → onset (planted w x) (duration w.length+15)) ∧
    (w.foldl act b≠.first → ¬detects (planted w x)) :=
  answer (before h) (ready h)

theorem vertical (u : Script) (b : State) :
    (u.foldl applyTo b=.first → onset (board u b) (date u.length+15)) ∧
    (u.foldl applyTo b≠.first → ¬detects (board u b)) := by
  have q := fixed (w:=padded 0 u) (packet _ b)
  rw [effect,strip,show duration (count 0 u.length)=date u.length by
    unfold duration coast date;omega] at q
  exact q

end Rule30.Copper.Weft
